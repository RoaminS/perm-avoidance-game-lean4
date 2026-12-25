module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PermAvoidGame.Model

@[expose] public section

namespace Arxiv2603_16004
open Finset
variable {n k : ℕ}

def cut (f : Fin k → Fin n) (x : Fin n) : Fin (k+1) :=
  ⟨(univ.filter fun i => f i < x).card, Nat.lt_succ_of_le (by
    simpa using (card_le_univ (univ.filter fun i => f i < x)))⟩

lemma cut_sep (f : Fin k → Fin n) {x y : Fin n} {i : Fin k}
    (h : f i < x) (g : y ≤ f i) : cut f y < cut f x := by
  change (univ.filter fun j => f j < y).card < (univ.filter fun j => f j < x).card
  apply Finset.card_lt_card
  constructor
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hj).2 (g.trans_lt h)⟩
  · intro he
    exact (not_lt.mpr g) (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i,h⟩))).2

lemma cut_same (f : Fin k → Fin n) {x y : Fin n} (e : cut f x = cut f y)
    (i : Fin k) : f i < x ↔ f i < y := by
  constructor
  · intro h
    exact lt_of_not_ge fun g => (cut_sep f h g).ne e.symm
  · intro h
    exact lt_of_not_ge fun g => (cut_sep f h g).ne e

section Chains
variable {α β : Type} [LinearOrder β] (c : Fin n → α) (v : Fin n → β)

def chainAt (x : Fin n) (s : Finset (Fin n)) : Prop :=
  (∀ a ∈ s, c a = c x ∧ a ≤ x ∧ v a ≤ v x) ∧ StrictMonoOn v (s : Set (Fin n))

lemma longest : ∃ L : Fin n → Finset (Fin n),
    (∀ x, chainAt c v x (L x)) ∧
    ∀ x y, x < y → c x = c y → v x < v y → (L x).card < (L y).card := by
  classical
  have aux (x : Fin n) : ∃ s, chainAt c v x s ∧
      ∀ t, chainAt c v x t → t.card ≤ s.card := by
    let A := univ.filter (chainAt c v x)
    have h : A.Nonempty := ⟨∅, by simp [A, chainAt, StrictMonoOn]⟩
    obtain ⟨s,hs,hm⟩ := exists_max_image A Finset.card h
    exact ⟨s,(mem_filter.mp hs).2,fun t ht => hm t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
  choose L hL hmax using aux
  refine ⟨L,hL,?_⟩
  intro x y hxy hc hv
  have h := hL x
  have hy : y ∉ L x := fun hy => hxy.not_ge (h.1 y hy).2.1
  have ha : chainAt c v y (insert y (L x)) := by
    constructor
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨rfl,le_rfl,le_rfl⟩
      obtain ⟨e,h1,h2⟩ := h.1 a ha
      exact ⟨e.trans hc,h1.trans hxy.le,h2.trans hv.le⟩
    · intro a ha b hb hab
      rcases mem_insert.mp hb with rfl | hb'
      · exact (h.1 a (mem_of_mem_insert_of_ne ha hab.ne)).2.2.trans_lt hv
      rcases mem_insert.mp ha with rfl | ha'
      · exact False.elim (hab.not_ge ((h.1 b hb').2.1.trans hxy.le))
      · exact h.2 ha' hb' hab
  exact lt_of_lt_of_le (by rw [card_insert_of_notMem hy]; omega) (hmax y _ ha)

lemma extract {x : Fin n} {s : Finset (Fin n)} (h : chainAt c v x s) (hs : k < s.card) :
    ∃ r : Fin (k+1) → Fin n, StrictMono r ∧ (∀ i, c (r i) = c x) ∧ StrictMono (v ∘ r) := by
  let e := s.orderEmbOfFin (show s.card = s.card from rfl)
  let r := fun i : Fin (k+1) => e (Fin.castLE hs i)
  have hr : StrictMono r := fun _ _ hij => e.strictMono hij
  have hm (i) : r i ∈ s := orderEmbOfFin_mem _ _ _
  exact ⟨r, hr, fun i => (h.1 _ (hm i)).1, fun i j hij => h.2 (hm i) (hm j) (hr hij)⟩
end Chains

def turn (d : Bool) (x : Fin n) : Fin n := if d then x.rev else x

lemma turn_lt (d : Bool) (x y : Fin n) :
    turn d x < turn d y ↔ if d then y < x else x < y := by
  cases d <;> simp [turn, Fin.rev_lt_rev]

def cell (σ : Equiv.Perm (Fin n)) (f : Fin k → Fin n) (x : Fin n) :=
  (cut f x, cut (σ ∘ f) (σ x))

lemma large (σ : Equiv.Perm (Fin n)) (f : Fin k → Fin n) (hn : (k+1)^4 < n) :
    ∃ (r : Fin (k+1) → Fin n) (d : Bool), StrictMono r ∧
      (∀ i j, cell σ f (r i) = cell σ f (r j)) ∧
      ∀ i j, σ (r i) < σ (r j) ↔ turn d i < turn d j := by
  let c := cell σ f
  obtain ⟨A,hA,h1⟩ := longest c σ
  obtain ⟨B,hB,h2⟩ := longest c (fun i => (OrderDual.toDual (σ i)))
  by_cases ha : ∃ x, k < (A x).card
  · obtain ⟨x,hx⟩ := ha
    obtain ⟨r,hr,hc,hm⟩ := extract c σ (hA x) hx
    exact ⟨r,false,hr,fun i j => (hc i).trans (hc j).symm,fun _ _ => hm.lt_iff_lt⟩
  by_cases hb : ∃ x, k < (B x).card
  · obtain ⟨x,hx⟩ := hb
    obtain ⟨r,hr,hc,hm⟩ := extract c _ (hB x) hx
    refine ⟨r,true,hr,fun i j => (hc i).trans (hc j).symm,fun i j => ?_⟩
    rw [turn_lt]
    simp only [↓reduceIte]
    exact (show (OrderDual.toDual (σ (r j))) < OrderDual.toDual (σ (r i)) ↔ j < i from hm.lt_iff_lt)
  push Not at ha hb
  let lab : Fin n → (Fin (k+1) × Fin (k+1)) × Fin (k+1) × Fin (k+1) :=
    fun x => (c x,⟨(A x).card,Nat.lt_succ_of_le (ha x)⟩,⟨(B x).card,Nat.lt_succ_of_le (hb x)⟩)
  have aux (x y) (h : x < y) (e : lab x = lab y) : False := by
    have hc : c x = c y := congrArg Prod.fst e
    rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with l | l
    · exact (h1 x y h hc l).ne (congrArg (fun z => z.2.1.val) e)
    · exact (h2 x y h hc l).ne (congrArg (fun z => z.2.2.val) e)
  have inj : Function.Injective lab := by
    intro x y e
    exact le_antisymm (le_of_not_gt fun h => aux y x h e.symm)
      (le_of_not_gt fun h => aux x y h e)
  have h := Fintype.card_le_of_injective lab inj
  simp only [Fintype.card_fin,Fintype.card_prod] at h
  exact False.elim (hn.not_ge (h.trans_eq (by ring)))

structure Pool (σ : Equiv.Perm (Fin n)) (f : Fin k → Fin n) where
  b : Fin n
  d : Bool
  r : Fin k → Fin n
  mono : StrictMono r
  dir : ∀ i j, σ (r i) < σ (r j) ↔ turn d i < turn d j
  sep : ∀ a, f a ≠ b
  side : ∀ a i, (f a < r i ↔ f a < b) ∧ (r i < f a ↔ b < f a)
  vert : ∀ a i, (σ (f a) < σ (r i) ↔ σ (f a) < σ b) ∧
    (σ (r i) < σ (f a) ↔ σ b < σ (f a))

lemma opposite {α : Type} [LinearOrder α] {a b c : α}
    (h : a < b ↔ a < c) (hb : a ≠ b) (hc : a ≠ c) : b < a ↔ c < a := by
  grind

lemma getPool (σ : Equiv.Perm (Fin n)) (f : Fin k → Fin n) (hk : 3 ≤ k)
    (hn : (k+1)^4 < n) : Nonempty (Pool σ f) := by
  obtain ⟨r,d,hr,hc,hd⟩ := large σ f hn
  let z : Fin k := ⟨0,by omega⟩
  have sep (a : Fin k) (i : Fin k) : f a ≠ r i.castSucc := by
    intro he
    have hl := hr (Fin.castSucc_lt_last i)
    have e : cut f (r i.castSucc) = cut f (r (Fin.last k)) :=
      congrArg Prod.fst (hc i.castSucc (Fin.last k))
    exact (cut_sep f (i := a) (x := r (Fin.last k)) (by rw [he]; exact hl) (le_of_eq he.symm)).ne e
  refine ⟨⟨r z.castSucc,d,fun i => r i.castSucc,fun _ _ h => hr (Fin.castSucc_lt_castSucc_iff.mpr h),
    ?_, fun a => sep a z, ?_, ?_⟩⟩
  · intro i j
    rw [hd,turn_lt,turn_lt]
    simp only [Fin.castSucc_lt_castSucc_iff]
  · intro a i
    have h := cut_same f (congrArg Prod.fst (hc i.castSucc z.castSucc)) a
    exact ⟨h,opposite h (sep a i) (sep a z)⟩
  · intro a i
    have h := cut_same (σ ∘ f) (congrArg Prod.snd (hc i.castSucc z.castSucc)) a
    exact ⟨h,opposite h (σ.injective.ne (sep a i)) (σ.injective.ne (sep a z))⟩

end Arxiv2603_16004
