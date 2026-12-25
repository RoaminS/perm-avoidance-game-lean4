module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PermAvoidGame.Block

@[expose] public section

namespace Arxiv2603_16004
open Finset
variable {n k : ℕ}

variable {σ : Equiv.Perm (Fin n)} {f : Fin k → Fin n}
namespace Pool
variable (P : Pool σ f) (S : Finset (Fin n))

lemma shrink {p : Equiv.Perm (Fin k)} {g : Fin k → Fin n}
    (h : pick (P.X S) (P.Y S) p g) :
    pick (P.X (S ∩ univ.image g)) (P.Y (S ∩ univ.image g)) p g := by
  have e (i) : P.base (S ∩ univ.image g) (g i) = P.base S (g i) := by
    simp [base]
  simpa only [pick,StrictMono,Function.comp_apply,X,Y,e] using h

lemma transfer {g u : Fin k → Fin n}
    (hg : Function.Injective g) (hu : Function.Injective u)
    (sg : S ⊆ univ.image g) (su : S ⊆ univ.image u) (i : Fin k) :
    ∃ j, P.base S (g i) = P.base S (u j) := by
  by_cases hi : g i ∈ S
  · obtain ⟨j,_,hj⟩ := mem_image.mp (su hi)
    exact ⟨j,by rw [hj]⟩
  have ex : ∃ j, u j ∉ S := by
    by_contra! h
    have e : univ.image u ⊆ S := image_subset_iff.mpr (fun j _ => h j)
    have hcard : (univ.image g).card ≤ S.card := by
      have hh := card_le_card e
      rw [card_image_of_injective _ hg]
      rwa [card_image_of_injective _ hu] at hh
    apply hi
    rw [eq_of_subset_of_card_le sg hcard]
    exact mem_image_of_mem g (mem_univ i)
  obtain ⟨j,hj⟩ := ex
  exact ⟨j,by simp [base,hi,hj]⟩

lemma endpoints {g u : Fin k → Fin n} {p q : Equiv.Perm (Fin k)}
    (hg : pick (P.X S) (P.Y S) p g) (hu : pick (P.X S) (P.Y S) q u)
    (sg : S ⊆ univ.image g) (su : S ⊆ univ.image u)
    (a b : Fin k) (ha : ∀ i, a ≤ i) (hb : ∀ i, i ≤ b) :
    P.base S (g a) ≤ P.base S (u a) ∧ P.base S (u b) ≤ P.base S (g b) := by
  have mg : Monotone (P.base S ∘ g) := by
    intro i j hij
    change P.base S (g i) ≤ P.base S (g j)
    exact le_of_not_gt fun h => (hg.1.monotone hij).not_gt (key_step _ _ h)
  obtain ⟨i,hi⟩ := P.transfer S (Function.Injective.of_comp hu.1.injective)
    (Function.Injective.of_comp hg.1.injective) su sg a
  obtain ⟨j,hj⟩ := P.transfer S (Function.Injective.of_comp hu.1.injective)
    (Function.Injective.of_comp hg.1.injective) su sg b
  rw [hi,hj]
  exact ⟨mg (ha i),mg (hb j)⟩

lemma order_test {g : Fin k → Fin n} {p : Equiv.Perm (Fin k)}
    (hg : pick (P.X S) (P.Y S) p g) (a b : Fin k) (hab : a < b) :
    p a < p b ↔ σ (P.base S (g a)) < σ (P.base S (g b)) ∨
      (P.base S (g a) = P.base S (g b) ∧ P.d = false) := by
  have h : P.X S (g a) < P.X S (g b) := hg.1 hab
  rw [hg.2,Y,Y,key_lt,Equiv.apply_eq_iff_eq,turn_lt]
  simp only [X,key_lt] at h
  by_cases e : P.base S (g a) = P.base S (g b)
  · have l : g a < g b := by grind
    cases P.d <;> simp [e,l,l.not_gt]
  · simp [e]

lemma separate {p : Equiv.Perm (Fin k)} {g u : Fin k → Fin n}
    (hk : 3 ≤ k)
    (hg : pick (P.X S) (P.Y S) p g) (hu : pick (P.X S) (P.Y S) (reversePattern p) u)
    (sg : S ⊆ univ.image g) (su : S ⊆ univ.image u) : False := by
  let a : Fin k := ⟨0,by omega⟩
  let b := a.rev
  have ha (i : Fin k) : a ≤ i := Nat.zero_le _
  have hb (i : Fin k) : i ≤ b := by simp only [b,a,Fin.le_def,Fin.val_rev]; omega
  have h : a < b := by simp only [b,a,Fin.lt_def,Fin.val_rev]; omega
  have e := P.endpoints S hg hu sg su a b ha hb
  have l := P.endpoints S hu hg su sg a b ha hb
  have eq := P.order_test S hg a b h
  rw [le_antisymm e.1 l.1, le_antisymm l.2 e.2, ← P.order_test S hu a b h] at eq
  change p a < p b ↔ p a.rev < p b.rev at eq
  have hr : b.rev = a := Fin.rev_rev _
  rw [hr] at eq
  change p a < p b ↔ p b < p a at eq
  exact (lt_or_gt_of_ne (p.injective.ne h.ne)).elim
    (fun t => (eq.mp t).not_ge t.le) (fun t => (eq.mpr t).not_ge t.le)

include P in
lemma isolate {p : Equiv.Perm (Fin k)} (hk : 3 ≤ k) (hf : StrictMono f)
    (hp : ∀ i j, p i < p j ↔ σ (f i) < σ (f j)) :
    ∃ τ : Equiv.Perm (Fin n), (∀ q : Equiv.Perm (Fin k), Contains τ q → Contains σ q) ∧
      (Contains τ p ∨ Contains τ (reversePattern p)) ∧
      ¬ (Contains τ p ∧ Contains τ (reversePattern p)) := by
  classical
  let A := univ.image f
  let good (T : Finset (Fin n)) := ∃ g, pick (P.X T) (P.Y T) p g ∨
    pick (P.X T) (P.Y T) (reversePattern p) g
  let B := A.powerset.filter good
  have ha : A ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    f, Or.inl (P.initial hf hp)⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image B Finset.card ⟨A,ha⟩
  have sub := mem_powerset.mp (mem_filter.mp ht).1
  obtain ⟨τ,he⟩ := P.perm T
  refine ⟨τ,?_,?_,?_⟩
  · intro q hq
    obtain ⟨g,hg⟩ := (he q).mp hq
    exact P.project T (fun a h => by simpa [A] using sub h) hg
  · obtain ⟨g,hg⟩ := (mem_filter.mp ht).2
    exact hg.elim (fun h => Or.inl ((he _).mpr ⟨g,h⟩)) (fun h => Or.inr ((he _).mpr ⟨g,h⟩))
  · have cover (g : Fin k → Fin n) (h : good (T ∩ univ.image g)) : T ⊆ univ.image g := by
      have hB : T ∩ univ.image g ∈ B := mem_filter.mpr
        ⟨mem_powerset.mpr (Finset.Subset.trans inter_subset_left sub),h⟩
      have e := eq_of_subset_of_card_le inter_subset_left (hmin _ hB)
      intro x hx
      rw [← e] at hx
      exact (mem_inter.mp hx).2
    rintro ⟨l,r⟩
    obtain ⟨g,hg⟩ := (he _).mp l
    obtain ⟨u,hu⟩ := (he _).mp r
    exact P.separate T hk hg hu (cover g ⟨g,Or.inl (P.shrink T hg)⟩)
      (cover u ⟨u,Or.inr (P.shrink T hu)⟩)

end Pool
end Arxiv2603_16004
