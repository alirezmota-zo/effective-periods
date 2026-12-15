import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Group.Irreducible.Defs

/-!
# Irreducible factorizations from a bound for one element

A bound on the number of nonunit factors descends strictly through every
nontrivial splitting. This argument uses only the monoid operations.
-/
namespace PeriodFactor
variable {A : Type*} [Monoid A]

def FactorBound (a : A) (d : ℕ) : Prop :=
  ∀ l : List A, l.prod = a → (∀ b ∈ l, ¬ IsUnit b) → l.length ≤ d

namespace FactorBound
variable {a b c : A} {d : ℕ}

theorem unit_of_zero (h : FactorBound a 0) : IsUnit a := by
  by_contra ha
  have hf := h [a] (by simp) (by simpa using ha)
  exact Nat.not_succ_le_zero _ hf

theorem left (h : FactorBound a (d+1)) (he : a = b*c) (hc : ¬ IsUnit c) :
    FactorBound b d := by
  intro l hl hn
  have he' : (l ++ [c]).prod = a := by rw [List.prod_append,List.prod_singleton,hl,he]
  have h' := h (l ++ [c]) he' (by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hn x hx
    · exact List.mem_singleton.mp hx ▸ hc)
  rw [List.length_append,List.length_singleton] at h'
  exact Nat.le_of_succ_le_succ h'

theorem right (h : FactorBound a (d+1)) (he : a = b*c) (hb : ¬ IsUnit b) :
    FactorBound c d := by
  intro l hl hn
  apply Nat.le_of_succ_le_succ
  exact h (b :: l) (by rw [List.prod_cons,hl,he]) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hb
    · exact hn x hx)

theorem irreducible_of_one (h : FactorBound a 1) (ha : ¬ IsUnit a) : Irreducible a := by
  rcases irreducible_or_factor ha with hi|⟨b,c,hb,hc,he⟩
  · exact hi
  · exact (hb (h.left he hc).unit_of_zero).elim

theorem two (h : FactorBound a 2) (he : a = b*c) (hb : ¬ IsUnit b) (hc : ¬ IsUnit c) :
    Irreducible b ∧ Irreducible c :=
  ⟨(h.left he hc).irreducible_of_one hb,(h.right he hb).irreducible_of_one hc⟩

theorem atoms (h : FactorBound a d) (ha : ¬ IsUnit a) :
    ∃ l : List A, l.prod = a ∧ (∀ b ∈ l, Irreducible b) ∧ l.length ≤ d := by
  induction d generalizing a with
  | zero => exact (ha h.unit_of_zero).elim
  | succ d ih =>
    rcases irreducible_or_factor ha with hi|⟨b,c,hb,hc,he⟩
    · exact ⟨[a],by simp,by simpa using hi,by simp⟩
    obtain ⟨l,hl,il,_⟩ := ih (h.left he hc) hb
    obtain ⟨m,hm,im,_⟩ := ih (h.right he hb) hc
    have hp : (l ++ m).prod = a := by rw [List.prod_append,hl,hm,he]
    have hi : ∀ x ∈ l ++ m, Irreducible x :=
      fun x hx => (List.mem_append.mp hx).elim (il x) (im x)
    exact ⟨l ++ m,hp,hi,h _ hp (fun x hx => (hi x hx).not_isUnit)⟩

end FactorBound
end PeriodFactor
