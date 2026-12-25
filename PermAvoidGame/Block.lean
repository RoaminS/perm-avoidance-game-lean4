module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PermAvoidGame.Reservoir

@[expose] public section

namespace Arxiv2603_16004
open Finset
variable {n k : ℕ}

def key (a b : Fin n) : ℕ := n * a.val + b.val

lemma key_step {a c : Fin n} (b d : Fin n) (h : a < c) : key a b < key c d := by
  have t := Nat.mul_le_mul_left n (show a.val + 1 ≤ c.val from h)
  rw [Nat.mul_add,Nat.mul_one] at t
  unfold key
  omega

lemma key_lt {a b c d : Fin n} :
    key a b < key c d ↔ a < c ∨ (a = c ∧ b < d) := by
  rcases lt_trichotomy a c with h | h | h
  · exact iff_of_true (key_step b d h) (.inl h)
  · subst c
    simp [key]
  · have := key_step d b h
    grind

lemma ranker (v : Fin n → ℕ) (hv : Function.Injective v) :
    ∃ e : Equiv.Perm (Fin n), ∀ i j, e i < e j ↔ v i < v j := by
  let s := Tuple.sort v
  have m : Monotone (v ∘ s) := Tuple.monotone_sort v
  have sm : StrictMono (v ∘ s) := m.strictMono_of_injective (hv.comp s.injective)
  refine ⟨s.symm,fun i j => ?_⟩
  rw [← sm.lt_iff_lt]
  simp

def pick (X Y : Fin n → ℕ) (p : Equiv.Perm (Fin k)) (g : Fin k → Fin n) : Prop :=
  StrictMono (X ∘ g) ∧ ∀ i j, p i < p j ↔ Y (g i) < Y (g j)

lemma realize (X Y : Fin n → ℕ) (hx : Function.Injective X) (hy : Function.Injective Y) :
    ∃ τ : Equiv.Perm (Fin n), ∀ p : Equiv.Perm (Fin k),
      Contains τ p ↔ ∃ g, pick X Y p g := by
  obtain ⟨x,ex⟩ := ranker X hx
  obtain ⟨y,ey⟩ := ranker Y hy
  refine ⟨x.symm.trans y,fun p => ⟨?_,?_⟩⟩
  · rintro ⟨f,hf,h⟩
    refine ⟨x.symm ∘ f,fun i j hij => (ex _ _).mp (by simpa using hf hij),
      fun i j => (h i j).trans (ey _ _)⟩
  · rintro ⟨g,hg,h⟩
    refine ⟨x ∘ g,fun i j hij => (ex _ _).mpr (hg hij),fun i j => ?_⟩
    simpa using (h i j).trans (ey (g i) (g j)).symm

variable {σ : Equiv.Perm (Fin n)} {f : Fin k → Fin n}
namespace Pool
variable (P : Pool σ f) (S : Finset (Fin n))

def base (i : Fin n) := if i ∈ S then i else P.b
def X (i : Fin n) := key (P.base S i) i
def Y (i : Fin n) := key (σ (P.base S i)) (turn P.d i)

lemma key_inj {a b c d : Fin n} (e : key a b = key c d) : b = d := by
  have h := @key_lt n a b c d
  have g := @key_lt n c d a b
  grind

lemma perm :
    ∃ τ : Equiv.Perm (Fin n), ∀ p : Equiv.Perm (Fin k),
      Contains τ p ↔ ∃ g, pick (P.X S) (P.Y S) p g := by
  apply realize
  · exact fun _ _ h => key_inj h
  · intro i j h
    have e : turn P.d i = turn P.d j := key_inj h
    cases hd : P.d <;> simp [turn,hd] at e <;> exact e

def back (g : Fin k → Fin n) (i : Fin k) := if g i ∈ S then g i else P.r i

lemma project {g : Fin k → Fin n} {p : Equiv.Perm (Fin k)}
    (hs : ∀ a ∈ S, ∃ i, f i = a) (hg : pick (P.X S) (P.Y S) p g) :
    Contains σ p := by
  have xx (i j) : P.X S (g i) < P.X S (g j) ↔ i < j := hg.1.lt_iff_lt
  refine ⟨P.back S g,?_,fun i j => (hg.2 i j).trans ?_⟩
  · intro i j hij
    have h := (xx i j).mpr hij
    by_cases hi : g i ∈ S <;> by_cases hj : g j ∈ S
    · simp [back,hi,hj]
      simp only [X,base,hi,hj,↓reduceIte,key_lt] at h
      grind
    · obtain ⟨a,ha⟩ := hs _ hi
      simp only [X,base,hi,hj,↓reduceIte,key_lt] at h
      simp only [← ha,P.sep a,false_and,or_false] at h
      simp only [back,hi,hj,↓reduceIte]
      rw [← ha]
      exact (P.side a j).1.mpr h
    · obtain ⟨a,ha⟩ := hs _ hj
      simp only [X,base,hi,hj,↓reduceIte,key_lt] at h
      simp only [← ha,(P.sep a).symm,false_and,or_false] at h
      simp only [back,hi,hj,↓reduceIte]
      rw [← ha]
      exact (P.side a i).2.mpr h
    · simpa only [back,hi,hj,↓reduceIte] using P.mono hij
  · by_cases hi : g i ∈ S <;> by_cases hj : g j ∈ S
    · simp only [Y,base,back,hi,hj,↓reduceIte,key_lt,Equiv.apply_eq_iff_eq]
      grind
    · obtain ⟨a,ha⟩ := hs _ hi
      simp only [Y,base,back,hi,hj,↓reduceIte,key_lt]
      simp only [← ha,Equiv.apply_eq_iff_eq,
        P.sep a,false_and,or_false]
      exact (P.vert a j).1.symm
    · obtain ⟨a,ha⟩ := hs _ hj
      simp only [Y,base,back,hi,hj,↓reduceIte,key_lt]
      simp only [← ha,Equiv.apply_eq_iff_eq,
        (P.sep a).symm,false_and,or_false]
      exact (P.vert a i).2.symm
    · have h := xx i j
      have l := xx j i
      simp [X,base,hi,hj,↓reduceIte,key_lt] at h l
      simp [Y,base,back,hi,hj,↓reduceIte,key_lt,P.dir,turn_lt,h,l]

lemma initial {p : Equiv.Perm (Fin k)} (hf : StrictMono f)
    (h : ∀ i j, p i < p j ↔ σ (f i) < σ (f j)) :
    pick (P.X (univ.image f)) (P.Y (univ.image f)) p f := by
  constructor
  · intro i j hij
    simp only [Function.comp_apply,X,base,mem_image_of_mem f (mem_univ _),↓reduceIte]
    exact key_step _ _ (hf hij)
  · intro i j
    rw [h]
    simp only [Y,base,mem_image_of_mem f (mem_univ _),↓reduceIte,key_lt,Equiv.apply_eq_iff_eq]
    grind

end Pool
end Arxiv2603_16004
