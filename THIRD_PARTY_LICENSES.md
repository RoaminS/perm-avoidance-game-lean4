# Third-Party Licenses & Attribution

## `google-deepmind/formal-conjectures` (Apache-2.0)

- **Upstream source:** `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean`
- **License:** Apache License 2.0 (Copyright 2026 The Formal Conjectures Authors)
- **Usage in this repository:** The seven definitions/inductives (`Contains`, `moves`, `IsPPosition`, `IsNPosition`, `reversePattern`, `avoiding`, `ReverseStrategyWins`) and both theorem signatures (`reverse_strategy_wins`, `second_player_wins`) are reproduced verbatim in `Challenge.lean` and `PermAvoidGame/Model.lean` (and proved in `Solution.lean` / `PermAvoidGame/Game.lean`).

## Mathlib4 (Apache-2.0)

- **Upstream source:** `https://github.com/leanprover-community/mathlib4` (pinned to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in `lake-manifest.json`)
- **License:** Apache License 2.0
