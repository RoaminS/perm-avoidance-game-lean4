# Reverse Strategy & Second-Player Win in the Permutation Avoidance Game (Ulfarsson Conjecture 2.9) in Lean 4

Machine-checked **Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`)** conceptual proof of **both open theorems** of Henning Ulfarsson's permutation avoidance game ([`arXiv:2603.16004`](https://arxiv.org/abs/2603.16004), Conjecture 2.9) — `Arxiv2603_16004.reverse_strategy_wins` and `Arxiv2603_16004.second_player_wins` (canonical unescaped Palomar namespace wrapper for upstream `Arxiv.«2603.16004».reverse_strategy_wins` and `Arxiv.«2603.16004».second_player_wins`), over all seven verbatim definitions/inductives from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean):

```lean
theorem reverse_strategy_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, ReverseStrategyWins n k Set.univ

theorem second_player_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, IsPPosition n k Set.univ
```

## Main Result & Scope

- For every pattern length $k \ge 3$ and every permutation length
  $$n \ge (k + 1)^4 + 1,$$
  the reverse strategy wins for Player II starting from all permutations of length $n$ (`ReverseStrategyWins n k Set.univ`), which immediately implies that the starting position is a $P$-position (`IsPPosition n k Set.univ`).
- The threshold $n_0 = (k + 1)^4 + 1$ is **sufficient** (no claim of sharpness or optimality is made, and smaller $n$ such as $k = 4, n = 5$ are not claimed to be wins; Ulfarsson already resolved $k = 3, 4$ for $n \ge 10$, leaving $k \ge 5$ open).
- **Purely conceptual proof (`9` P1 module files, `667` lines total):** the proof uses no pattern classification and no brute-force lookup tables; the cold full Lean build completes in **`147.37 s`** (`2 min 27 s`).
- The informal converse direction of the static characterization noted in [`docs/PROOF_v1.md`](docs/PROOF_v1.md) and the small-$n$ finite experiments in [`docs/ASTRA_REPORT_v1.md`](docs/ASTRA_REPORT_v1.md) are supplementary context outside the two audited Lean theorems.

## Proof Architecture (`9` P1 Module Files · `667` Lines)

1. **Monotone Reservoir in a Witness Cell (`PermAvoidGame/Reservoir.lean`):**
   Given a legal witness permutation $\sigma \in S_n$ containing an occurrence of $p \in S_k$ with $n > (k + 1)^4$, partitions all $n$ points into at most $(k + 1)^2$ grid cells according to how many points of the $p$-occurrence lie strictly to the left and strictly below. By pigeonhole, some cell holds $> k^2$ points, and Erdős–Szekeres inside that cell produces a monotone sequence of length $k + 1$. Dropping its last point (the only one that could belong to the occurrence) yields a $k$-point monotone reservoir comparing identically in both coordinates to every occurrence point (`getPool`).
2. **Block Inflation Preserving Pattern Containment (`PermAvoidGame/Block.lean`):**
   For any subset $S$ of the $p$-occurrence, constructs a permutation $\tau_S \in S_n$ retaining $S$ and filling the remaining $n - |S|$ positions with a monotone block in the reservoir's cell and direction, proving that every $k$-pattern contained in $\tau_S$ already occurs in $\sigma$.
3. **Minimality Over Both Orientations (`PermAvoidGame/Minimal.lean`):**
   Chooses $S$ of minimum cardinality for which $\tau_S$ contains either $p$ or $\mathrm{rev}(p)$. By minimality, every occurrence of $p$ or $\mathrm{rev}(p)$ in $\tau_S$ uses all of $S$ together with $k - |S|$ points inside the same monotone interval, so all such occurrences share the same order type. Because $p \neq \mathrm{rev}(p)$ for $k \ge 3$, $\tau_S$ cannot contain both (`isolate`).
4. **Game Induction & Both Main Theorems (`PermAvoidGame/Game.lean`, `Solution.lean`):**
   Proves that reversal-invariance and downward closure under $k$-pattern containment (`stable`) are preserved under removing $\{p, \mathrm{rev}(p)\}$ (`step_stable`), extracts a valid reverse reply (`reply` — taking $\tau_S$ or $\mathrm{rev}(\tau_S)$), proves `ReverseStrategyWins` by well-founded induction on $|X|$ (`win`), establishes `reverse_strategy_wins`, and deduces `IsPPosition` (`toP`) and `second_player_wins`.
5. **Non-Vacuity Witness (`PermAvoidGame/NonVacuity.lean`):**
   Exhibits an explicit legal move and certifies `ReverseStrategyWins 257 3 Set.univ ∧ IsPPosition 257 3 Set.univ` at $k = 3, n = 257 = 4^4 + 1$.

## Verification & Audit Summary

- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5` (`lake-manifest.json`).
- **Cold Full Build & Audit ([`audit/lean_audit_result.json`](audit/lean_audit_result.json)):** `lake_build_rc = 0`, `audit_check_rc = 0`, `comparator_rc = 0` (`18,266` Lake jobs, `147.37 s`, `warm_cache_hit = false`), `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` proof warnings, axioms strictly `[propext, Classical.choice, Quot.sound]` for both theorems.
- **Trusted Computing Base & Reserves:** See [`TRUST.md`](TRUST.md) (including the Colab `bwrap` reserve pending Bubblewrap-isolated Palomar Registry CI replay, and disclosure of the internal read-only AI review in [`docs/REVIEW_v1.md`](docs/REVIEW_v1.md)).

### 1. Formal Lean 4 Verification
```bash
lake build Challenge Solution
# Requires the Palomar comparator CLI:
lake comparator --config comparator.json
```

### 2. Supplementary Outside-Lean Finite Sanity Checks (Python 3 stdlib only)
```bash
python3 -I -B deliverable/verify_v1.py
```
This script runs supplementary outside-Lean finite checks across `k = 3, 4, 5` (`30,096` length tests, `12,066` minimal supports, `89,424` differential containment comparisons, and `6/6` guarded mutations rejected). Formal proof verification of `reverse_strategy_wins` and `second_player_wins` is performed exclusively by **Lean 4 and Comparator** (Section 1 above).

## License & Attribution

Licensed under **Apache-2.0** (`LICENSE`). Upstream attribution for `google-deepmind/formal-conjectures` and Mathlib4 is recorded in [`THIRD_PARTY_LICENSES.md`](THIRD_PARTY_LICENSES.md). Contact details are available via GitHub Issues on this repository.
