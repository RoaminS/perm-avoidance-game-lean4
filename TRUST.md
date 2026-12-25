# Trusted Computing Base & Verification Notes

## Audited Statements

- **Target declarations:**
  - `Arxiv2603_16004.reverse_strategy_wins`
  - `Arxiv2603_16004.second_player_wins`
  (canonical unescaped Palomar namespace wrappers for `Arxiv.«2603.16004».reverse_strategy_wins`
  and `Arxiv.«2603.16004».second_player_wins` from `google-deepmind/formal-conjectures`,
  `FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean`).
- **Shared definitions:** All seven definitions/inductives (`Contains`, `moves`, `IsPPosition`,
  `IsNPosition`, `reversePattern`, `avoiding`, `ReverseStrategyWins`) match upstream verbatim.
- **Lean toolchain:** `leanprover/lean4:v4.36.0`, Mathlib pinned to commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in `lake-manifest.json`.
- **Trusted axioms:** Only Lean 4's three standard axioms `[propext, Classical.choice, Quot.sound]`
  for both theorems (recorded in `audit/print_axioms.log` and `audit/lean_audit_result.json`).
- **Forbidden constructs:** Zero `sorry` outside `Challenge.lean` (which intentionally contains the
  two Palomar challenge stubs), zero `admit`, zero `native_decide`, zero custom `axiom`
  declarations, zero proof warnings.

## Scope & Explicit Non-Claims

- The formal proof establishes the explicit sufficient threshold $n \ge (k + 1)^4 + 1$ for every
  $k \ge 3$ without claiming optimality or settling smaller lengths $n < (k + 1)^4 + 1$.
- The informal converse direction of the static characterization in `docs/PROOF_v1.md` and the
  small-$n$ trap experiments in `docs/ASTRA_REPORT_v1.md` are outside the audited Lean targets.
- The Python script `deliverable/verify_v1.py` performs supplementary outside-Lean sanity checks
  and plays no role in the Lean kernel's trusted computing base.

## Colab Sandbox Reserve & Review Disclosure

- **Bubblewrap (`bwrap`) reserve:** In the Google Colab build VM used prior to submission
  (`audit/comparator.log`), `bwrap` was unavailable, so `lake comparator` was run with
  `--inadvisably-no-sandbox`, where Lean's default kernel reported
  `Lean default kernel accepts the solution / Your solution is okay!`. Full Bubblewrap-isolated
  comparator verification is performed independently by Palomar Registry CI upon submission.
- **Review disclosure:** `docs/REVIEW_v1.md` records an internal read-only review conducted by two
  automated AI reviewer sessions directed by Romain Kocupyr; no external human peer review has
  taken place prior to submission.
