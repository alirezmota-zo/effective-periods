import ExactEndpoints

/-!
# Logarithms of algebraic numbers from two one-letter segments

A waypoint on the line of imaginary part one suffices. Use i when the
target has nonzero real part and 1+i otherwise. The second segment then
has exactly one endpoint on the imaginary axis.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set
set_option maxHeartbeats 1100000

private theorem ratio_segment {a b : ℂ}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hab : a ≠ b)
    (h : ∀ t ∈ Icc (0:ℝ) 1, a + (t:ℂ)*(b-a) ≠ 0) :
    ∃ z ∈ segmentsAt 1, Complex.exp z = b/a := by
  let w : Fin 1 → ℂ := fun _ => 0
  refine ⟨segmentValue a b w,⟨a,b,w,ha,hb,hab,fun _ => isAlgebraic_zero,
    fun _ t ht => h t (Ioo_subset_Icc_self ht),segment_integrable (fun _ => h),rfl⟩,?_⟩
  rw [exp_segment_ratio a b w h]
  simp only [w,sub_zero]

private theorem waypoint {b : ℂ} (hb : b ≠ 0) :
    ∃ a : ℂ, IsAlgebraic ℚ a ∧ a.im = 1 ∧ a ≠ b ∧
      ∀ t ∈ Icc (0:ℝ) 1, a + (t:ℂ)*(b-a) ≠ 0 := by
  have hi : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 4) (by decide)
    rw [Complex.I_pow_four]
    exact isAlgebraic_one
  by_cases h : b.re = 0
  · refine ⟨1 + Complex.I,isAlgebraic_one.add hi,by simp,?_,?_⟩
    · intro e
      have he := congrArg Complex.re e
      simp [h] at he
    intro t _ he
    have hr := congrArg Complex.re he
    simp [h] at hr
    have ht : t = 1 := by linarith
    apply hb
    simpa [ht] using he
  refine ⟨Complex.I,hi,Complex.I_im,?_,?_⟩
  · intro e
    exact h (e ▸ Complex.I_re)
  intro t _ he
  have hr := congrArg Complex.re he
  have hz : t * b.re = 0 := by simpa using hr
  have ht : t = 0 := (mul_eq_zero.mp hz).resolve_right h
  simp [ht,Complex.I_ne_zero] at he

/-- Every nonzero algebraic number is the exponential of the sum
of two convergent weight-one segment values. -/
theorem algebraic_as_unit_segments {b : ℂ} (h : IsAlgebraic ℚ b) (hb : b ≠ 0) :
    ∃ y ∈ segmentsAt 1, ∃ z ∈ segmentsAt 1, b = Complex.exp (y + z) := by
  obtain ⟨a,ha,hi,hab,hb'⟩ := waypoint hb
  have hn : a ≠ 0 := by intro e; simp [e] at hi
  have h1 : (1 : ℂ) ≠ a := by intro e; simp [← e] at hi
  have h0 : ∀ t ∈ Icc (0:ℝ) 1, (1:ℂ) + (t:ℂ)*(a-1) ≠ 0 := by
    intro t _ he
    have ht : t = 0 := by simpa [hi] using congrArg Complex.im he
    simp [ht] at he
  obtain ⟨y,hy,ey⟩ := ratio_segment isAlgebraic_one ha h1 h0
  obtain ⟨z,hz,ez⟩ := ratio_segment ha h hab hb'
  refine ⟨y,hy,z,hz,?_⟩
  rw [Complex.exp_add,ey,ez,div_one,mul_comm,div_mul_cancel₀ _ hn]

theorem log_as_unit_segments {x : ℂ} (h : IsAlgebraic ℚ (Complex.exp x)) :
    ∃ y ∈ segmentsAt 1, ∃ z ∈ segmentsAt 1, Complex.exp x = Complex.exp (y + z) :=
  algebraic_as_unit_segments h (Complex.exp_ne_zero x)

#print axioms algebraic_as_unit_segments
#print axioms log_as_unit_segments
end PeriodFactor.Numbers
