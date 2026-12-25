module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

namespace Arxiv2603_16004

/-- Verbatim definitions from `FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean`. -/
def Contains {n k : ℕ} (σ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j, p i < p j ↔ σ (f i) < σ (f j)

def moves (n k : ℕ) (X : Set (Equiv.Perm (Fin n))) : Set (Set (Equiv.Perm (Fin n))) :=
  {Y | ∃ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) ∧ Y = {σ ∈ X | ¬ Contains σ p}}

mutual

inductive IsPPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X : Set (Equiv.Perm (Fin n))) (h : ∀ Y ∈ moves n k X, IsNPosition n k Y) :
      IsPPosition n k X

inductive IsNPosition (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X Y : Set (Equiv.Perm (Fin n))) (hY : Y ∈ moves n k X) (h : IsPPosition n k Y) :
      IsNPosition n k X

end

def reversePattern {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  Fin.revPerm.trans p

def avoiding {n k : ℕ} (X : Set (Equiv.Perm (Fin n))) (p : Equiv.Perm (Fin k)) :
    Set (Equiv.Perm (Fin n)) :=
  {σ ∈ X | ¬ Contains σ p}

inductive ReverseStrategyWins (n k : ℕ) : Set (Equiv.Perm (Fin n)) → Prop
  | intro (X : Set (Equiv.Perm (Fin n)))
      (hlegal : ∀ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) →
        ∃ σ ∈ avoiding X p, Contains σ (reversePattern p))
      (hrec : ∀ p : Equiv.Perm (Fin k), (∃ σ ∈ X, Contains σ p) →
        ReverseStrategyWins n k (avoiding (avoiding X p) (reversePattern p))) :
      ReverseStrategyWins n k X

end Arxiv2603_16004
