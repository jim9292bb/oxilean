//! Compact transport for a previously verified 3.x export.
//!
//! Keep all declarations, names, levels, and uncommon expressions as
//! newline-terminated JSON objects. The only binary records are applications
//! and binders. They have exactly the same pool and budget checks as NDJSON.
//! The normal text reader never interprets binary records.

use super::{parse::Reader, Limits, ReadStats};
use crate::error::{ExportError, ExportResult, Position};
use crate::json;
use crate::model::{ExportDecl, Meta};
use crate::records::{BinderRec, ExprRec};
use oxilean_kernel::BinderInfo;

/// File signature for the first compact encoding.
pub const COMPACT_MAGIC: &[u8] = b"OXG1\n";

fn unsigned(data: &mut &[u8], pos: Position) -> ExportResult<u32> {
    let mut value = 0;
    for shift in [0, 7, 14, 21, 28] {
        let (&b, rest) = data
            .split_first()
            .ok_or_else(|| ExportError::malformed(pos, "truncated integer"))?;
        *data = rest;
        if shift == 28 && b > 15 {
            break;
        }
        if shift > 0 && b == 0 {
            return Err(ExportError::malformed(pos, "overlong integer"));
        }
        value |= u32::from(b & 0x7f) << shift;
        if b & 0x80 == 0 {
            return Ok(value);
        }
    }
    Err(ExportError::malformed(pos, "compact integer exceeds u32"))
}

fn binary(reader: &mut Reader, tag: u8, data: &mut &[u8], pos: Position) -> ExportResult<()> {
    let index = reader.next_expr(pos)?;
    let child = |data: &mut &[u8]| {
        index
            .checked_sub(unsigned(data, pos)?)
            .ok_or_else(|| ExportError::malformed(pos, "invalid expression distance"))
    };
    let rec = match tag {
        0 => {
            reader.stats.expr_app += 1;
            ExprRec::App {
                fun: child(data)?,
                arg: child(data)?,
            }
        }
        1..=8 => {
            let info = match (tag - 1) % 4 {
                0 => BinderInfo::Default,
                1 => BinderInfo::Implicit,
                2 => BinderInfo::StrictImplicit,
                _ => BinderInfo::InstImplicit,
            };
            let binder = BinderRec {
                info,
                name: unsigned(data, pos)?,
                ty: child(data)?,
                body: child(data)?,
            };
            if tag <= 4 {
                reader.stats.expr_lam += 1;
                ExprRec::Lam(binder)
            } else {
                reader.stats.expr_forall += 1;
                ExprRec::ForallE(binder)
            }
        }
        _ => return Err(ExportError::malformed(pos, "unknown compact record")),
    };
    reader.append_expr(rec, pos)
}

/// Stream an OXG1 module using the normal materializer and declaration limits.
/// References in binary records are unsigned LEB128 distances to earlier
/// expression indices. Binder names are absolute indices into the name pool.
///
/// # Errors
/// Returns the first malformed, unsupported or over-budget record error, or
/// a failure from the caller's declaration handler.
pub fn read_compact(
    data: &[u8],
    limits: Limits,
    mut on_decl: impl FnMut(ExportDecl) -> ExportResult<()>,
) -> ExportResult<(Meta, ReadStats)> {
    let mut data = data
        .strip_prefix(COMPACT_MAGIC)
        .ok_or_else(|| ExportError::malformed(Position::line_only(1), "expected OXG1 header"))?;
    let mut reader = Reader::new(limits, true, false);
    let mut count = 0;
    while let Some((&first, tail)) = data.split_first() {
        count += 1;
        reader.stats.total_lines += 1;
        let pos = Position::line_only(count);
        if first == b'{' {
            let len = data
                .iter()
                .position(|&b| b == b'\n')
                .ok_or_else(|| ExportError::malformed(pos, "incomplete JSON record"))?;
            let value = json::parse(&data[..len]).map_err(|e| {
                ExportError::malformed(
                    Position::new(count, e.offset),
                    format!("invalid JSON: {}", e.message),
                )
            })?;
            data = &data[len + 1..];
            if !reader.has_meta() {
                reader.parse_meta(&value, count)?;
                continue;
            }
            reader.dispatch(&value, count)?;
            for (decl, _) in reader.pending.drain(..) {
                on_decl(decl)?;
            }
        } else {
            if !reader.has_meta() {
                return Err(ExportError::malformed(pos, "expected meta record"));
            }
            data = tail;
            binary(&mut reader, first, &mut data, pos)?;
        }
    }
    let (store, stats) = reader.finish(count)?;
    Ok((store.meta, stats))
}
