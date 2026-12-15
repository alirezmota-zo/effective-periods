import CMProducts
import CMReduction

/-! # Subtraction inside the monoid of effective CM labels

Pointwise domination suffices. The list of residual indicators has the
difference of the weights as its length.
-/
noncomputable section
namespace PeriodFactor.Numbers.CMPairs
open Galois

theorem remove_weight (xs : List Kind) {n : Γ → ℕ} {m : ℕ}
    (ho : Galois.ok n) (hw : CM.Weight Galois.c m n)
    (h : ∀ γ, n γ ≤ count xs γ) :
    ∃ ys : List Kind, ys.length = xs.length - m ∧
      ∀ γ, count xs γ = n γ + count ys γ := by
  have hd : CM.Weight Galois.c (xs.length - m) (fun γ => count xs γ - n γ) := by
    intro γ
    have ha := count_weight xs γ
    have hb := hw γ
    have hc := h γ
    have he := h (Galois.c γ)
    dsimp only
    omega
  obtain ⟨ys,hl,hc⟩ := layered (sub_ok (count_ok xs) ho) hd
  refine ⟨ys,hl,fun γ => ?_⟩
  rw [hc]
  exact (Nat.add_sub_of_le (h γ)).symm

theorem remove_one (xs : List Kind) (h : ∀ γ, 1 ≤ count xs γ) :
    ∃ ys : List Kind, ∀ γ, count xs γ = 1 + count ys γ := by
  obtain ⟨ys,_,e⟩ := remove_weight xs (const_ok 1) (m := 2) (fun _ => rfl) h
  exact ⟨ys,e⟩

theorem remove_common (a b : List Kind) (h : ∀ γ, count b γ ≤ count a γ) :
    ∃ ys : List Kind, ∀ γ, count a γ = count b γ + count ys γ := by
  obtain ⟨ys,_,e⟩ := remove_weight a (count_ok b) (count_weight b) h
  exact ⟨ys,e⟩

end PeriodFactor.Numbers.CMPairs
#check PeriodFactor.Numbers.CMPairs.remove_one
#check PeriodFactor.Numbers.CMPairs.remove_common
#print axioms PeriodFactor.Numbers.CMPairs.remove_one
#print axioms PeriodFactor.Numbers.CMPairs.remove_common
