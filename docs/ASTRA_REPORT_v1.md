# Mission 45 — Resolution of both statements

**SOLVED_PRIMARY** under the sealed local contract, 25 December 2026.
No external publication or registry validation took place.

## Result

For every k ≥ 3 and every n ≥ (k+1)^4+1, the reverse strategy wins
from the full set of permutations of length n. Consequently this is a
P-position. The threshold is sufficient and is not asserted to be sharp.
For k = 5 it gives n ≥ 1297. The proof does not settle every smaller n.

The key is to minimize the retained set of exceptional points over both
orientations, inside a single cell determined by the actual legal witness.
This precludes simultaneous occurrence, including when a pattern uses
only the block. The proof does not require classifying patterns.
See [the argument](PROOF_v1.md) and [the Lean game proof](../PermAvoidGame/Game.lean).

## Formal evidence

The [canonical audit](../audit/lean_audit_result.json) records
Lean 4.36.0, with toolchain fixed by the project, and the two targets

* Arxiv2603_16004.reverse_strategy_wins
* Arxiv2603_16004.second_player_wins

For each, the only dependencies reported by the axiom audit are
propext, Classical.choice and Quot.sound. Build, audit and comparison
returned 0, 0, 0. No forbidden hits, bad axioms or proof warnings.
The two expected statement placeholders are confined to Challenge.
The shared declarations match the sealed model after comment and
whitespace normalization. The uploaded project matches local files.
The theorem win proves the explicit sufficient bound. NonVacuity gives a
legal move and both conclusions at k = 3, n = 257.

The final build (20261225-061316_lean_build) forced a clean project,
without targets, on the same cpu-highmem VM. The Mathlib artifact cache
was available. Remote job time was 147.37 s, MCP time 155.6 s. The
proof is factored into a common rank construction, minimality, and game
induction. No large computational certificate needed compaction.
One session, five builds. MCP reported 0.01 CU by balance difference at
stop, with 0 active assignments afterwards. The reported difference is
not an independent billing measurement.

**Isolation caveat.** The first comparator attempt failed because bwrap
was unavailable. Colab retried with --inadvisably-no-sandbox. The default
Lean kernel accepted the solution in that run. See
[comparator log](../audit/comparator.log). This does not certify
sandboxed reproducibility or Palomar acceptance.

## Finite evidence and limitations

Run `python3 -I -B deliverable/verify_v1.py` from the workspace or the
extracted archive. The clean extraction returned identical output.
The verifier rejects optimized Python and checks six guarded mutations.

| k | Templates | Length tests | Minimum supports | Containment comparisons |
|---|---:|---:|---:|---:|
| 3 | 192 | 576 | 236 | 144 |
| 4 | 1,200 | 3,600 | 1,502 | 2,880 |
| 5 | 8,640 | 25,920 | 10,328 | 86,400 |

Every original motif, horizontal and vertical gap, and both directions
are covered. Length tests use n = 2k, 2k+1, 2k+2. The comparisons are
between a literal Python rendering of the Lean definition and rank
enumeration. The stress harness additionally made 170 checks, including
seeded evolutionary inputs. See [independent reviews](REVIEW_v1.md).
The first negative control for short blocks was replaced during test
development because both examples already contained an increasing triple.

Short traps for k = 5 were found at n = 6 through 9. For each logged
witness σ the allowed patterns are its 5-patterns and their reversals.
Brute force over every permutation of that length confirmed exactly two
legal witnesses containing both orientations and none containing only one.
At n = 5 no pattern can coexist with its distinct reverse. The 60 candidate
tests for n = 10 give no general conclusion. See logs/finite.jsonl and
logs/recheck_short.log. The universal Lean theorem excludes permanent traps.

## Sources and scope

Henning Ulfarsson, [arXiv 2603.16004](https://arxiv.org/abs/2603.16004),
Conjecture 2.9 and Sections 2 and 6. The small-length arguments use a
monotone endgame and explicit witnesses for k = 4. This proof instead
uses an arbitrary occurrence and two extremal choices.
Definitions and statements adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean)
under Apache-2.0 with canonical namespace and Mathlib imports.
See [trust boundaries](../TRUST.md).
No claim is made about priority or a change to the upstream repository.
ACCEPTÉ ≠ GO.
