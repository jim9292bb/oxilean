# Implis proof fixtures

The mathematical statements and main proof paths in `cases.json` are adapted from
[hhu-adam/Robo, Game/Levels/Implis](https://github.com/hhu-adam/Robo/tree/5e0a13ebf20bab4f1322964bcb28d731bae6d1f4/Game/Levels/Implis)
by the Robo contributors, licensed under [Apache-2.0](LICENSE).

`tools/implis/extract.py` removes comments, game prose, hints, alternative branches and
the optional theorem name. It normalizes header whitespace, keeps the original
binder syntax and main tactics, and records the tactic restrictions. These are
elaborator tests. No game assets or GameServer runtime are needed.
