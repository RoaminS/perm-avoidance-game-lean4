module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PermAvoidGame.Minimal

@[expose] public section

namespace Arxiv2603_16004
open Finset
variable {n k : ℕ}

lemma revrev (p : Equiv.Perm (Fin k)) : reversePattern (reversePattern p) = p := by
  apply Equiv.ext
  intro i
  change p i.rev.rev = p i
  rw [Fin.rev_rev]

lemma flipOcc {σ : Equiv.Perm (Fin n)} {p : Equiv.Perm (Fin k)}
    (h : Contains σ p) : Contains (reversePattern σ) (reversePattern p) := by
  obtain ⟨f,hf,hp⟩ := h
  refine ⟨fun i => (f i.rev).rev,?_,?_⟩
  · intro i j hij
    exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hij))
  · intro i j
    change p i.rev < p j.rev ↔ σ (f i.rev).rev.rev < σ (f j.rev).rev.rev
    rw [Fin.rev_rev,Fin.rev_rev,hp]

def stable (k : ℕ) (X : Set (Equiv.Perm (Fin n))) : Prop :=
  (∀ σ ∈ X, reversePattern σ ∈ X) ∧
  ∀ σ ∈ X, ∀ τ, (∀ q : Equiv.Perm (Fin k), Contains τ q → Contains σ q) → τ ∈ X

variable {X : Set (Equiv.Perm (Fin n))}

lemma step_stable (h : stable k X) (p : Equiv.Perm (Fin k)) :
    stable k (avoiding (avoiding X p) (reversePattern p)) := by
  constructor
  · rintro σ ⟨⟨hs,hp⟩,hr⟩
    refine ⟨⟨h.1 σ hs, fun t => hr ?_⟩, fun t => hp ?_⟩
    · simpa only [revrev] using flipOcc t
    · simpa only [revrev] using flipOcc t
  · rintro σ ⟨⟨hs,hp⟩,hr⟩ τ ht
    exact ⟨⟨h.2 σ hs τ ht, fun t => hp (ht _ t)⟩,fun t => hr (ht _ t)⟩

lemma reply (hk : 3 ≤ k) (hn : (k+1)^4 < n) (h : stable k X)
    (p : Equiv.Perm (Fin k)) (hp : ∃ σ ∈ X, Contains σ p) :
    ∃ σ ∈ avoiding X p, Contains σ (reversePattern p) := by
  obtain ⟨σ,hs,f,hf,ho⟩ := hp
  obtain ⟨P⟩ := getPool σ f hk hn
  obtain ⟨τ,ht,hor,hno⟩ := P.isolate hk hf ho
  have hx := h.2 σ hs τ ht
  rcases hor with l | r
  · refine ⟨reversePattern τ,⟨h.1 τ hx,fun t => hno ⟨l,?_⟩⟩,flipOcc l⟩
    simpa only [revrev] using flipOcc t
  · exact ⟨τ,⟨hx,fun t => hno ⟨t,r⟩⟩,r⟩

lemma win (hk : 3 ≤ k) (hn : (k+1)^4 < n) (h : stable k X) :
    ReverseStrategyWins n k X := by
  classical
  induction X using WellFounded.induction (measure (fun X : Set (Equiv.Perm (Fin n)) =>
    X.toFinset.card)).wf with
  | h X ih =>
    refine .intro X (reply hk hn h) ?_
    rintro p ⟨σ,hs,hp⟩
    refine ih _ ?_ (step_stable h p)
    apply Finset.card_lt_card
    constructor
    · intro τ ht
      rw [Set.mem_toFinset] at ht ⊢
      exact ht.1.1
    · intro he
      have hh := he (Set.mem_toFinset.mpr hs)
      rw [Set.mem_toFinset] at hh
      exact hh.1.2 hp

theorem reverse_strategy_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, ReverseStrategyWins n k Set.univ := by
  exact ⟨(k+1)^4+1,fun _ hn => win hk hn ⟨fun _ _ => trivial,fun _ _ _ _ => trivial⟩⟩

lemma toP (h : ReverseStrategyWins n k X) : IsPPosition n k X := by
  induction h with
  | intro X legal _ ih =>
    refine .intro X ?_
    rintro Y ⟨p,hp,rfl⟩
    exact .intro _ _ ⟨reversePattern p,legal p hp,rfl⟩ (ih p hp)

theorem second_player_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, IsPPosition n k Set.univ := by
  obtain ⟨m,hm⟩ := reverse_strategy_wins k hk
  exact ⟨m,fun n h => toP (hm n h)⟩

end Arxiv2603_16004
