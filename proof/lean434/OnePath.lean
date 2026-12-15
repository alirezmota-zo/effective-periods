import PeriodFactor.Endpoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The exponential of a one-letter segment integral

For a straight path avoiding the pole, the quotient of the exponential
of the running integral by the displacement from the pole is constant.
This argument makes no choice of a logarithm.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory
set_option maxHeartbeats 1500000

theorem segment_one_interval (a b : ℂ) (w : Fin 1 → ℂ) :
    segmentValue a b w =
      ∫ t : ℝ in (0:ℝ)..1, (b-a) / (a + (t:ℂ)*(b-a) - w 0) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h : simplex 1 0 1 = e ⁻¹' Ioo 0 1 := by
    ext x
    constructor
    · exact fun hx => hx.1 0
    intro hx
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact hx
    exact (hij.ne (Subsingleton.elim i j)).elim
  have hk : segmentKernel a b w =
      fun x => (b-a) / (a + (e x : ℂ)*(b-a) - w 0) := by
    funext x
    rw [segmentKernel,Fintype.prod_unique]
    rfl
  rw [segmentValue,h,hk,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding (fun t => (b-a) / (a + (t:ℂ)*(b-a) - w 0)) _

theorem exp_segment_ratio (a b : ℂ) (w : Fin 1 → ℂ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, a + (t:ℂ)*(b-a) ≠ w 0) :
    Complex.exp (segmentValue a b w) = (b - w 0) / (a - w 0) := by
  let d (t : ℝ) := a + (t:ℂ)*(b-a) - w 0
  let f (t : ℝ) := (b-a) / d t
  let G (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  let Q (x : ℝ) := Complex.exp (G x) / d x
  have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : d x ≠ 0 := sub_ne_zero.mpr (h x hx)
  have hm : Measurable f := by unfold f d; fun_prop
  have hc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ContinuousAt f x := by
    exact continuousAt_const.div (by unfold d; fun_prop) (hn x hx)
  have hd (x : ℝ) : HasDerivAt d (b-a) x := by
    have ho : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    simpa only [one_mul] using ((ho.mul_const (b-a)).const_add a).sub_const (w 0)
  have hG (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt G (f x) x := by
    have hi : IntervalIntegrable f volume 0 x := by
      apply ContinuousOn.intervalIntegrable_of_Icc hx.1
      exact fun t ht => (hc t ⟨ht.1,ht.2.trans hx.2⟩).continuousWithinAt
    exact intervalIntegral.integral_hasDerivAt_right hi
      hm.stronglyMeasurable.stronglyMeasurableAtFilter (hc x hx)
  have hQ (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt Q 0 x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hq := (hG x hx).cexp.fun_div (hd x) (hn x hx)
    have he : Complex.exp (G x) * f x * d x = Complex.exp (G x) * (b-a) := by
      rw [mul_assoc,show f x = (b-a) / d x from rfl,div_mul_cancel₀ _ (hn x hx)]
    rw [he,sub_self,zero_div] at hq
    exact hq
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Q) (f' := fun _ => (0:ℂ)) hQ (by simp)
  have he : Q 1 = Q 0 := sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero] using hi.symm)
  have h0 : G 0 = 0 := by simp [G]
  have ha : d 0 = a - w 0 := by simp [d]
  have hb : d 1 = b - w 0 := by simp [d]
  unfold Q at he
  rw [h0,Complex.exp_zero] at he
  have hz := (div_eq_iff (hn 1 (right_mem_Icc.mpr zero_le_one))).mp he
  rw [segment_one_interval]
  change Complex.exp (G 1) = _
  rw [hz,ha,hb,one_div,mul_comm,div_eq_mul_inv]

theorem exp_segment_one {w : Fin 1 → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i))
    (hn : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t : ℂ) ≠ w i)
    (hl : w 0 ≠ 0) (hr : w (Fin.last 0) ≠ 1) :
    IsAlgebraic ℚ (Complex.exp (segmentValue 0 1 w)) := by
  have h : ∀ t ∈ Icc (0:ℝ) 1, (0:ℂ) + (t:ℂ)*(1-0) ≠ w 0 := by
    intro t ht
    simp only [sub_zero,mul_one,zero_add]
    rcases ht.1.eq_or_lt with he|he
    · rw [← he,Complex.ofReal_zero]
      exact hl.symm
    rcases ht.2.eq_or_lt with hf|hf
    · rw [hf,Complex.ofReal_one]
      exact hr.symm
    exact hn 0 t ⟨he,hf⟩
  rw [exp_segment_ratio 0 1 w h,div_eq_mul_inv]
  exact (isAlgebraic_one.sub (hw 0)).mul (isAlgebraic_zero.sub (hw 0)).inv

#print axioms exp_segment_ratio
#print axioms exp_segment_one
end PeriodFactor.Numbers
