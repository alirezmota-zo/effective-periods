module

public import PeriodFactor.Segment
public import PeriodFactor.Analytic
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


/-!
# Convergent endpoint words

In a simplex of dimension N the left endpoint pole is forbidden on the
smallest coordinate and the right endpoint pole on the largest one. Taking
the N-th power lets each set of singular factors be bounded by the product of
all the corresponding reciprocal distances to power N−1. The resulting
majorant is a product of integrable beta kernels.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory
open scoped Classical
variable {d : ℕ}

namespace Endpoint
def pole (a w : ℂ) (t : ℝ) : ℝ := if a = w then t⁻¹ else 1

lemma pole_pos (a w : ℂ) {t : ℝ} (ht : 0 < t) : 0 < pole a w t := by
  unfold pole
  split <;> positivity

lemma bound (w : Fin (d+1) → ℂ) (a : ℂ)
    (f : Fin (d+1) → ℝ) (e : Fin (d+1)) (he : a ≠ w e)
    (hf : ∀ i, f i ∈ Ioo 0 1) (h : ∀ i, f e ≤ f i) :
    (∏ i, pole a (w i) (f i)) ^ (d+1) ≤ (∏ i, (f i)⁻¹)^d := by
  let p := fun i ↦ pole a (w i) (f i)
  let g := fun i ↦ (f i)⁻¹
  let s := Finset.univ.erase e
  have hp (i) : 0 < p i := pole_pos _ _ (hf i).1
  have hle (i) : p i ≤ g i := by
    unfold p pole g
    split
    · exact le_rfl
    · exact one_le_inv₀ (hf i).1 |>.mpr (hf i).2.le
  have hpos : 0 < ∏ i, p i := Finset.prod_pos fun i _ ↦ hp i
  have hr : ∏ i, p i = ∏ i ∈ s, p i :=
    (Finset.prod_erase _ (by simp [p,pole,he] : p e = 1)).symm
  have h₁ : ∏ i, p i ≤ ∏ i ∈ s, g i := by
    rw [hr]
    exact Finset.prod_le_prod₀ (fun i _ ↦ (hp i).le) (fun i _ ↦ hle i)
  have h₂ : ∏ i, p i ≤ g e ^ d := by
    rw [hr]
    have hcomp : ∏ i ∈ s, p i ≤ ∏ _i ∈ s, g e :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hp i).le) fun i _ ↦
        (hle i).trans (by simpa [g] using one_div_le_one_div_of_le (hf e).1 (h i))
    simpa [s] using hcomp
  change (∏ i, p i) ^ (d+1) ≤ (∏ i, g i)^d
  rw [pow_succ, ← Finset.prod_erase_mul Finset.univ g (Finset.mem_univ e), mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ hpos.le h₁ d) h₂ hpos.le
    (pow_nonneg (hpos.le.trans h₁) d)

def exponent (d : ℕ) : ℝ := 1 / ((d : ℝ) + 1)

lemma beta_pow {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) :
    Analytic.kernel (exponent d) x ^ (d+1) = (x⁻¹)^d * ((1-x)⁻¹)^d := by
  have hp := mul_pos h.1 (sub_pos.mpr h.2)
  have he : (exponent d - 1) * ((d+1 : ℕ) : ℝ) = -(d:ℝ) := by
    unfold exponent
    push_cast
    field_simp
    ring
  rw [Analytic.kernel, ← Real.rpow_mul_natCast hp.le, he, Real.rpow_neg hp.le,
    Real.rpow_natCast, mul_pow, mul_inv, inv_pow, inv_pow]

lemma poles_beta {w : Fin (d+1) → ℂ} {a b : ℂ}
    (h0 : a ≠ w 0) (h1 : b ≠ w (Fin.last d))
    {x : Fin (d+1) → ℝ} (hx : x ∈ simplex (d+1) 0 1) :
    (∏ i, pole a (w i) (x i)) * (∏ i, pole b (w i) (1 - x i)) ≤
      ∏ i, Analytic.kernel (exponent d) (x i) := by
  have hy (i) : 1 - x i ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr (hx.1 i).2, sub_lt_self _ (hx.1 i).1⟩
  have hl := bound w a x 0 h0 hx.1 (fun i ↦ hx.2.monotone (Fin.zero_le i))
  have hr := bound w b (fun i ↦ 1 - x i) (Fin.last d) h1 hy
    (fun i ↦ sub_le_sub_left (hx.2.monotone (Fin.le_last i)) 1)
  have hp : 0 ≤ ∏ i, pole a (w i) (x i) :=
    Finset.prod_nonneg (fun i _ ↦ (pole_pos _ _ (hx.1 i).1).le)
  have hq : 0 ≤ ∏ i, pole b (w i) (1 - x i) :=
    Finset.prod_nonneg (fun i _ ↦ (pole_pos _ _ (hy i).1).le)
  apply (pow_le_pow_iff_left₀ (mul_nonneg hp hq)
    (Finset.prod_nonneg fun i _ ↦ (Analytic.kernel_pos (hx.1 i) _).le)
    (Nat.succ_ne_zero d)).mp
  rw [mul_pow]
  have hbeta : (∏ i, Analytic.kernel (exponent d) (x i)) ^ (d+1) =
      (∏ i, (x i)⁻¹)^d * (∏ i, (1-x i)⁻¹)^d := by
    rw [← Finset.prod_pow]
    simp_rw [show ∀ i, Analytic.kernel (exponent d) (x i) ^ (d+1) =
      ((x i)⁻¹)^d * ((1-x i)⁻¹)^d from fun i ↦ beta_pow (hx.1 i)]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]
  rw [hbeta]
  exact mul_le_mul hl hr (pow_nonneg hq _) ((pow_nonneg hp _).trans hl)

lemma letter_bound {a b w : ℂ} (hab : a ≠ b)
    (hn : ∀ t ∈ Ioo (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioo (0:ℝ) 1,
      ‖(b - a) / (a + (t : ℂ) * (b - a) - w)‖ ≤ M * pole a w t * pole b w (1-t) := by
  have nz := sub_ne_zero.mpr hab.symm
  by_cases ha : a = w
  · subst w
    refine ⟨1,zero_le_one, fun t ht ↦ ?_⟩
    rw [add_sub_cancel_left, div_mul_eq_div_div_swap, div_self nz]
    simp [pole, hab.symm, abs_of_pos ht.1]
  by_cases hb : b = w
  · subst w
    refine ⟨1,zero_le_one, fun t ht ↦ ?_⟩
    rw [show a + (t : ℂ) * (b - a) - b = -(((1 - t : ℝ) : ℂ) * (b-a)) by
      push_cast; ring]
    rw [div_neg, div_mul_eq_div_div_swap, div_self nz, norm_neg, one_div,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ht.2).le]
    simp [pole,ha]
  have hcont : ContinuousOn (fun t : ℝ ↦ (b - a) / (a + (t : ℂ) * (b - a) - w))
      (Icc 0 1) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      apply sub_ne_zero.mpr
      rcases ht.1.eq_or_lt with rfl | hl
      · simpa using ha
      rcases ht.2.eq_or_lt with rfl | hr
      · simpa using hb
      exact hn _ ⟨hl,hr⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 0 M, le_max_left _ _, fun t ht ↦ ?_⟩
  simpa [pole,ha,hb] using (hM t (Ioo_subset_Icc_self ht)).trans (le_max_right 0 M)

lemma majorant (d : ℕ) : IntegrableOn
    (fun x : Fin (d+1) → ℝ ↦ ∏ i, Analytic.kernel (exponent d) (x i))
    (simplex (d+1) 0 1) := by
  let S := Set.univ.pi (fun _ : Fin (d+1) ↦ Ioo (0:ℝ) 1)
  have hi : IntegrableOn (Analytic.kernel (exponent d)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Analytic.kernel_integrable (by unfold exponent; positivity))
  have hb : IntegrableOn
      (fun x : Fin (d+1) → ℝ ↦ ∏ i, Analytic.kernel (exponent d) (x i)) S := by
    have hr : (volume : Measure (Fin (d+1) → ℝ)).restrict S =
        Measure.pi (fun _ ↦ volume.restrict (Ioo (0:ℝ) 1)) :=
      Measure.restrict_pi_pi (fun _ : Fin (d+1) ↦ volume) (fun _ ↦ Ioo 0 1)
    rw [IntegrableOn, hr]
    exact Integrable.fintype_prod (f := fun _ ↦ Analytic.kernel (exponent d)) (fun _ ↦ hi)
  exact hb.mono_set (fun _ hx ↦ Set.mem_univ_pi.mpr hx.1)

end Endpoint
open Endpoint

/-- Only the first and last letters have to avoid the corresponding endpoint.
The other letters may equal either endpoint, with arbitrary repetitions. -/
theorem segment_endpoint_integrable {a b : ℂ} (hab : a ≠ b) {w : Fin (d+1) → ℂ}
    (hn : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w i)
    (h0 : a ≠ w 0) (h1 : b ≠ w (Fin.last d)) :
    IntegrableOn (segmentKernel a b w) (simplex (d+1) 0 1) := by
  choose M hM hbound using (fun i ↦ letter_bound hab (hn i))
  have hcont : ContinuousOn (segmentKernel a b w) (simplex (d+1) 0 1) := by
    unfold segmentKernel
    apply continuousOn_finsetProd
    intro i _
    apply ContinuousOn.div
    · exact continuousOn_const
    · fun_prop
    · intro x hx
      exact sub_ne_zero.mpr (hn _ _ (hx.1 i))
  apply Integrable.mono' (Integrable.const_mul (majorant d) (∏ i, M i))
    (hcont.aestronglyMeasurable (Vertical.measurable_simplex _ _))
  apply ae_restrict_of_forall_mem (Vertical.measurable_simplex _ _)
  intro x hx
  rw [segmentKernel, Complex.norm_prod]
  have H := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hbound i (x i) (hx.1 i))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc] at H
  exact H.trans (mul_le_mul_of_nonneg_left (poles_beta h0 h1 hx)
    (Finset.prod_nonneg (fun i _ ↦ hM i)))

theorem segment_endpoint_mem {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (hab : a ≠ b) {w : Fin (d+1) → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i))
    (hn : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w i)
    (h0 : a ≠ w 0) (h1 : b ≠ w (Fin.last d)) :
    segmentValue a b w ∈ P :=
  segment_mem ha hb hab hw hn (segment_endpoint_integrable hab hn h0 h1)

end PeriodFactor.Numbers
