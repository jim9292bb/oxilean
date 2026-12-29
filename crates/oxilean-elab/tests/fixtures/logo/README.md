# Logo proof fixtures

The mathematical statements and primary tactic paths in `cases.json` are adapted
from [hhu-adam/Robo, Game/Levels/Logo](https://github.com/hhu-adam/Robo/tree/5e0a13ebf20bab4f1322964bcb28d731bae6d1f4/Game/Levels/Logo)
by the Robo contributors, licensed under [Apache-2.0](LICENSE).

`python3 tools/implis/extract.py "$ROBO" --world logo` reproduces these 14
entries from the pinned checkout. It removes teaching instructions, optional
branches and comments, keeps the tactic grouping including nested bullets,
normalizes header whitespace and records the restrictions. No reference proof
term, game prose, illustration or runtime dependency is included.

The same fixture exercises the native elaborator and the WASM API. See
[replay instructions](../../../../../tools/implis/README.md).
