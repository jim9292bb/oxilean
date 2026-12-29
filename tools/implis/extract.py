"""Re-extract the primary proofs in the pinned Robo checkout as JSON on stdout.

This reads the 14 known files of Logo or Implis. It is deliberately not a GameServer parser.
Comments, hints, and alternative Branch blocks are not part of the primary path.
"""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

pin = "5e0a13ebf20bab4f1322964bcb28d731bae6d1f4"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("root", type=Path, nargs="?", default=Path("Robo"))
parser.add_argument("--world", choices=["logo", "implis"], default="implis")
args = parser.parse_args()
root = args.root
if (
    subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    != pin
):
    sys.exit(f"expected hhu-adam/Robo at {pin}")


def clean(s):
    i = 0
    buf = []
    depth = 0
    quote = False
    while i < len(s):
        x = s[i]
        pair = s[i : i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
                buf.append("  ")
                continue
            if pair == "-/":
                depth -= 1
                i += 2
                buf.append("  ")
                continue
        elif quote:
            if x == "\\":
                i += 2
                buf.append("  ")
                continue
            if x == '"':
                quote = False
        elif pair == "--":
            j = s.find("\n", i)
            if j == -1:
                break
            buf.append(" " * (j - i))
            i = j
            continue
        elif pair == "/-":
            depth = 1
            i += 2
            buf.append("  ")
            continue
        elif x == '"':
            quote = True
        else:
            buf.append(x)
            i += 1
            continue
        buf.append("\n" if x == "\n" else " ")
        i += 1
    return "".join(buf)


def tactics(source, kind):
    m = re.search(rf"^{kind} +(.+)$", source, re.MULTILINE)
    return m[1].split() if m else []


cases = []
for p in sorted((root / "Game/Levels" / args.world.capitalize()).glob("*.lean")):
    s = clean(p.read_text(encoding="utf-8"))
    n = re.search(r"^Level +(\d+)", s, re.MULTILINE)[1]
    st = re.search(r"^Statement\b(.*?):=\s*by\b", s, re.MULTILINE | re.DOTALL)
    hdr = " ".join(st.group(1).split())
    hdr = re.sub(r"^[^:({\[⦃\s]+", "", hdr, count=1).strip()
    tail = s[st.end() :].splitlines()
    proof = []
    branch = None
    bullet = None
    for line in tail:
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        if indent == 0:
            break
        if branch is not None:
            if indent > branch:
                continue
            branch = None
        if line.strip() == "Branch":
            branch = indent
            continue
        if line.lstrip().startswith("· Hint"):
            bullet = indent
            continue
        if line.lstrip().startswith("Hint"):
            continue
        if bullet is not None:
            if indent != bullet + 2:
                raise ValueError("unexpected tactic indent after a leading hint")
            line = " " * bullet + "· " + line.lstrip()
            bullet = None
        proof.append(line.rstrip())
    if bullet is not None:
        raise ValueError("expected tactic after a leading hint")

    cases.append(
        {
            "level": int(n),
            "file": p.name,
            "statement": hdr,
            "proof": "\n".join(proof),
            "only": tactics(s, "OnlyTactic"),
            "disabled": tactics(s, "DisabledTactic"),
        }
    )

if [c["level"] for c in cases] != list(range(1, 15)):
    sys.exit("expected all 14 levels in order")
print(json.dumps(cases, ensure_ascii=False, indent=2))
