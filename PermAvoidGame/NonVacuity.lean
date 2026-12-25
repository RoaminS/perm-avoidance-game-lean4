module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PermAvoidGame.Game

@[expose] public section

namespace Arxiv2603_16004
open Finset
variable {n k : ℕ}

example : ∃ σ ∈ (Set.univ : Set (Equiv.Perm (Fin 257))),
    Contains σ (Equiv.refl (Fin 3)) := by
  refine ⟨Equiv.refl _,Set.mem_univ _,fun i => Fin.castLE (by decide : 3 ≤ 257) i,?_,?_⟩
  · exact fun _ _ h => h
  · exact fun _ _ => Iff.rfl

example : ReverseStrategyWins 257 3 Set.univ ∧ IsPPosition 257 3 Set.univ := by
  have h : ReverseStrategyWins 257 3 Set.univ :=
    win (by decide) (by decide) ⟨fun _ _ => trivial,fun _ _ _ _ => trivial⟩
  exact ⟨h,toP h⟩

end Arxiv2603_16004
