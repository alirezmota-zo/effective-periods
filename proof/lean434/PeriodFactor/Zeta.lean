import PeriodFactor.Numbers
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.PSeries

/-!
# A numerical integral for every integer zeta value above 1

The geometric expansion on an open cube has summable integrals of its norms.
This gives absolute convergence even at the singular corner and exhibits
the value of the complex zeta function as a generator of the effective ring.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial

def cube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi (fun _ ↦ Ioo 0 1)

theorem semi_cube (n : ℕ) : Semi n (cube n) := by
  have h : ∀ s : Finset (Fin n), Semi n {x | ∀ i ∈ s, x i ∈ Ioo 0 1} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (Semi.le (n := n) 0 0)
    | @insert i s _ ih =>
      have hi := (Semi.lt (n := n) 0 (X i)).inter (Semi.lt (X i) 1)
      simp only [map_zero, map_one, aeval_X] at hi
      simp only [Finset.forall_mem_insert]
      exact hi.inter ih
  simpa [cube, Set.pi] using h Finset.univ

private theorem cube_prod {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : x ∈ cube n) :
    0 ≤ ∏ i, x i ∧ (∏ i, x i) < 1 := by
  have h : ∀ i, x i ∈ Ioo 0 1 := Set.mem_univ_pi.mp hx
  refine ⟨Finset.prod_nonneg (fun i _ ↦ (h i).1.le), ?_⟩
  simpa using Finset.prod_lt_prod_of_nonempty₀ (f := x) (g := fun _ ↦ 1)
    (s := Finset.univ) (fun i _ ↦ (h i).1) (fun i _ ↦ (h i).2)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private theorem cube_pow (n m : ℕ) :
    IntegrableOn (fun x : Fin n → ℝ ↦ (∏ i, x i) ^ m) (cube n) ∧
    (∫ x in cube n, (∏ i, x i) ^ m) = 1 / (m + 1 : ℝ) ^ n := by
  have hr : (volume : Measure (Fin n → ℝ)).restrict (cube n) =
      Measure.pi (fun _ : Fin n ↦ volume.restrict (Ioo (0 : ℝ) 1)) :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ volume) (fun _ ↦ Ioo 0 1)
  simp only [IntegrableOn, hr, ← Finset.prod_pow]
  constructor
  · have hi : IntegrableOn (fun y : ℝ ↦ y ^ m) (Ioo 0 1) :=
      ((continuous_id.pow m).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    exact Integrable.fintype_prod (f := fun _ : Fin n ↦ fun y : ℝ ↦ y ^ m) (fun _ ↦ hi)
  · rw [integral_fintype_prod_eq_pow (fun y : ℝ ↦ y ^ m), Fintype.card_fin,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp

private theorem zeta_sum {n : ℕ} (hn : 1 < n) :
    Summable (fun m : ℕ ↦ 1 / (m + 1 : ℝ) ^ n) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hn)

theorem zeta_cube_integral {n : ℕ} (hn : 1 < n) :
    (∫ x in cube n, (1 - ∏ i, x i)⁻¹) = ∑' m : ℕ, 1 / (m + 1 : ℝ) ^ n := by
  have hm : MeasurableSet (cube n) := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioo)
  let F : ℕ → (Fin n → ℝ) → ℝ := fun m x ↦ (∏ i, x i) ^ m
  have hi : ∀ m, Integrable (F m) (volume.restrict (cube n)) := fun m ↦ (cube_pow n m).1
  have hs : Summable (fun m ↦ ∫ x in cube n, ‖F m x‖) := by
    apply (zeta_sum hn).congr
    intro m
    rw [← (cube_pow n m).2]
    apply setIntegral_congr_fun hm
    intro x hx
    exact (Real.norm_of_nonneg (pow_nonneg (cube_prod (by omega) hx).1 m)).symm
  calc
    _ = ∫ x in cube n, ∑' m, F m x := by
      apply setIntegral_congr_fun hm
      intro x hx
      exact (tsum_geometric_of_lt_one (cube_prod (by omega) hx).1
        (cube_prod (by omega) hx).2).symm
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hi hs]
      exact tsum_congr fun m ↦ (cube_pow n m).2

theorem zeta_cube {n : ℕ} (hn : 1 < n) :
    riemannZeta (n : ℂ) = ((∫ x in cube n, (1 - ∏ i, x i)⁻¹ : ℝ) : ℂ) := by
  rw [zeta_cube_integral hn, Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow]
  · simp only [Complex.cpow_natCast, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  · simpa using hn

theorem zeta_mem {n : ℕ} (hn : 1 < n) : riemannZeta (n : ℂ) ∈ P := by
  have hi : IntegrableOn (fun x : Fin n → ℝ ↦ (1 - ∏ i, x i)⁻¹) (cube n) := by
    by_contra h
    have hpos : 0 < ∫ x in cube n, (1 - ∏ i, x i)⁻¹ := by
      rw [zeta_cube_integral hn]
      exact (zeta_sum hn).tsum_pos (fun m ↦ by positivity) 0 (by norm_num)
    exact hpos.ne' (integral_undef h)
  rw [zeta_cube hn]
  let q : MvPolynomial (Fin n) ℚ := 1 - ∏ i, X i
  have hq : ∀ x ∈ cube n, aeval x q ≠ (0 : ℝ) := by
    intro x hx
    simp only [q, map_sub, map_one, map_prod, aeval_X]
    exact (sub_pos.mpr (cube_prod (by omega) hx).2).ne'
  simpa only [q, map_sub, map_one, map_prod, aeval_X, one_div] using
    integral_mem (semi_cube n) 1 q hq (by
      simpa only [q, map_sub, map_one, map_prod, aeval_X, one_div] using hi)

theorem zetaThree_mem : riemannZeta 3 ∈ P := by
  simpa using zeta_mem (n := 3) (by decide)

def zetaThree : P := ⟨_, zetaThree_mem⟩

end PeriodFactor.Numbers
