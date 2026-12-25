module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

/-!
# A permutation avoidance game (`Arxiv/2603.16004`)

All definitions (`Contains`, `moves`, `IsPPosition`, `IsNPosition`, `reversePattern`, `avoiding`,
`ReverseStrategyWins`) and both theorem signatures (`reverse_strategy_wins`, `second_player_wins`)
are reproduced verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean`), using the canonical unescaped
Palomar namespace `Arxiv2603_16004`.

Reference: Henning Ulfarsson, *A Permutation Avoidance Game with Reverse Replies and Monotone
Traps*, `arXiv:2603.16004` (Conjecture 2.9).
-/

namespace Arxiv2603_16004

/-- A permutation $\sigma$ of `Fin n` contains a pattern `p` of length `k` if some `k` positions of
$\sigma$, read left to right, are order-isomorphic to `p`. -/
def Contains {n k : ℕ} (σ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j, p i < p j ↔ σ (f i) < σ (f j)

/-- The positions reachable in one move from `X` when the pattern length is `k`: choose a pattern
contained in some permutation of `X` and keep the permutations of `X` that avoid it. -/
def moves (n k : ℕ) (X : Set (Equiv.Perm (Fin n))) : Set (Set (Equiv.Perm (Fin n))) :=
  {Y | ∃ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) ∧ Y = {σ ∈ X | ¬ Contains σ p}}

mutual

/-- A $P$-position: the player to move loses, so every move leads to an $N$-position. -/
inductive IsPPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X : Set (Equiv.Perm (Fin n))) (h : ∀ Y ∈ moves n k X, IsNPosition n k Y) :
      IsPPosition n k X

/-- An $N$-position: the player to move wins, so some move leads to a $P$-position. -/
inductive IsNPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X Y : Set (Equiv.Perm (Fin n))) (hY : Y ∈ moves n k X) (h : IsPPosition n k Y) :
      IsNPosition n k X

end

/-- The reverse of a pattern: the pattern read from right to left. -/
def reversePattern {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  Fin.revPerm.trans p

/-- The permutations of `X` that avoid the pattern `p`. -/
def avoiding {n k : ℕ} (X : Set (Equiv.Perm (Fin n))) (p : Equiv.Perm (Fin k)) :
    Set (Equiv.Perm (Fin n)) :=
  {σ ∈ X | ¬ Contains σ p}

/-- The reverse strategy wins from `X` with Player I to move. -/
inductive ReverseStrategyWins (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X : Set (Equiv.Perm (Fin n)))
      (hlegal : ∀ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) →
        ∃ σ ∈ avoiding X p, Contains σ (reversePattern p))
      (hrec : ∀ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) →
        ReverseStrategyWins n k (avoiding (avoiding X p) (reversePattern p))) :
      ReverseStrategyWins n k X

/-- **Conjecture 2.9.** For every pattern length $k \ge 3$ and all sufficiently large $n$, the
reverse strategy wins for Player II in the game started from all permutations of length $n$. -/
theorem reverse_strategy_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, ReverseStrategyWins n k Set.univ := by
  sorry

/-- For every pattern length $k \ge 3$, the second player wins the game started from all
permutations of length $n$, for all sufficiently large $n$ (a consequence of
`reverse_strategy_wins`). -/
theorem second_player_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, IsPPosition n k Set.univ := by
  sorry

end Arxiv2603_16004
