module

public import PeriodFactor.Simplex
public import Mathlib.Tactic.Linarith

@[expose] public section


/-!
# Translating real algebraic punctures

Independent translations put each real pole at zero. The shifted inequalities
have algebraic constants on rational linear forms and are still rational
semialgebraic by the algebraic cut lemma.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial
variable {d : ℕ}

theorem semi_shift {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    {w : Fin d → ℝ} (hw : ∀ i, IsAlgebraic ℚ (w i)) :
    Semi d ((· + w) ⁻¹' simplex d a b) := by
  have hs : Semi d {x | ∀ i, x i + w i ∈ Ioo a b} := by
    apply Semi.all
    intro i
    have h := semi_open_interval (ha.sub (hw i)) (hb.sub (hw i)) i
    simpa only [mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt] using h
  have H : Semi d {x | ∀ i j, i < j → x i + w i < x j + w j} := by
    apply Semi.all
    intro i
    apply Semi.all
    intro j
    by_cases h : i < j
    · have F := ((cut_mem ((hw i).sub (hw j))).pullback
        (fun _ ↦ (X j - X i : MvPolynomial (Fin d) ℚ))).compl
      refine Eq.mpr (congrArg (Semi d) ?_) F
      ext x
      simp only [h, mem_setOf_eq, forall_const, mem_compl_iff, mem_preimage, map_sub, aeval_X]
      constructor <;> intro h' <;> linarith
    · simpa [h] using Semi.le (n := d) 0 0
  exact hs.inter H

theorem real_simplex_mem {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    {w : Fin d → ℝ} (hw : ∀ i, IsAlgebraic ℚ (w i))
    (hn : ∀ i, w i ∉ Ioo a b)
    (hi : IntegrableOn (fun x : Fin d → ℝ ↦ ∏ i, (x i - w i)⁻¹) (simplex d a b)) :
    ((∫ x in simplex d a b, ∏ i, (x i - w i)⁻¹ : ℝ) : ℂ) ∈ P := by
  let s := simplex d a b
  let F := fun x : Fin d → ℝ ↦ ∏ i, (x i - w i)⁻¹
  let q : MvPolynomial (Fin d) ℚ := ∏ i, X i
  have he (x : Fin d → ℝ) : aeval x q = ∏ i, x i := by simp [q]
  have hq : ∀ x ∈ ((· + w) ⁻¹' s), aeval x q ≠ 0 := by
    intro x hx
    rw [he]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have H : x i + w i ∈ Ioo a b := hx.1 i
    intro h
    exact hn i (by simpa [h] using H)
  have hp := measurePreserving_add_right volume w
  have hi' := (hp.integrableOn_comp_preimage (measurableEmbedding_addRight w)).mpr hi
  have hmem := integral_mem (semi_shift ha hb hw) 1 q hq (by
    simpa only [map_one, one_div, he, Finset.prod_inv_distrib, Function.comp_def,
      Pi.add_apply, add_sub_cancel_right] using hi')
  rw [← hp.setIntegral_preimage_emb (measurableEmbedding_addRight w) F s]
  simpa only [F, Pi.add_apply, add_sub_cancel_right, Finset.prod_inv_distrib, map_one, one_div,
    he] using hmem

end PeriodFactor.Numbers
