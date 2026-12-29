// Check the actual wasm-bindgen "web" artifact with Node.js, without a server.
import { strict as assert } from "node:assert";
import { readFile } from "node:fs/promises";
import { join } from "node:path";

const [dir, proofs, world = "implis"] = process.argv.slice(2);
if (!dir || !proofs || !["logo", "implis"].includes(world)) {
  throw new Error("Usage: node tools/implis/check-wasm.mjs <bindgen-output> <proofs.json> [logo|implis]");
}
const cases = JSON.parse(await readFile(new URL(
  `../../crates/oxilean-elab/tests/fixtures/${world}/cases.json`, import.meta.url
), "utf8"));
const native = JSON.parse(await readFile(proofs, "utf8"));
const js = await readFile(join(dir, "oxilean_wasm.js"), "base64");
const { default: init, checkTacticProof } = await import("data:text/javascript;base64," + js);
await init({ module_or_path: await readFile(join(dir, "oxilean_wasm_bg.wasm")) });

function reject(statement, script) {
  const r = checkTacticProof(statement, script);
  assert.equal(r.verified, false, script);
  assert.equal(r.proof, undefined);
  assert(r.diagnostics.length > 0);
}

assert.deepEqual(cases.map(c => c.level), Array.from({length: 14}, (_, i) => i + 1));
for (const c of cases) {
  const { level, statement, proof, only, disabled } = c;
  const r = checkTacticProof(statement, proof);
  assert.equal(r.verified, true, JSON.stringify({ level, diagnostics: r.diagnostics }));
  assert.deepEqual(r.diagnostics, []);
  const { ty, term, axioms } = native.find(p => p.name === "robo" + level);
  assert.deepEqual(r.proof, { ty, term, axioms });
  const lines = proof.split("\n");
  assert.deepEqual(r.steps.map(s => s.name), lines.flatMap(l => {
    const words = l.trim().split(/\s+/);
    return words.slice(0, words[0] === "·" ? 2 : 1);
  }));
  for (const step of r.steps) {
    assert(!disabled.includes(step.name));
    assert(!only.length || only.includes(step.name));
    assert.equal(step.error, undefined);
    assert(step.before.length > 0);
  }
  assert.equal(r.steps.at(-1).after.length, 0);
  reject(statement, [...lines.slice(0, -1), "  sorry"].join("\n"));
  reject(statement, lines.slice(0, -1).join("\n"));
  console.log("PASS", c.file, r.steps.length, "steps", axioms);
}
reject(": False", "exact _expected");
reject(": False", "exact _submission");
reject(": True", "exact True.intro\naxiom injected : False");
reject(": False", "exact injected");
reject(": False", "admit");
reject("(P Q : Prop) (h : P) : Q", "exact h");
console.log("14/14 WASM certificates match native output, 34 negative cases rejected");
