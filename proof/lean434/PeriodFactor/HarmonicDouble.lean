import PeriodFactor.HarmonicBase

/-!
# Specializations of nested harmonic sums

The harmonic word lists the largest denominator first. The numerical
period definitions use the opposite order. Absolute summability licenses
the change in summation order at depth two.
-/

noncomputable section
namespace PeriodFactor.Harmonic
open Finset

theorem A_single {a : ℕ} (ha : 0 < a) (n : ℕ) :
    A [a] n = 1 / (n:ℝ)^a := by
  cases n with
  | zero => simp [zero_pow ha.ne']
  | succ n => simp [A_succ]

theorem Z_single {a : ℕ} (ha : 1 < a) :
    (Z [a] : ℂ) = riemannZeta (a : ℂ) := by
  have hs : Summable (A [a]) :=
    (Real.summable_one_div_nat_pow.mpr ha).congr fun n => (A_single (by omega) n).symm
  rw [Numbers.zeta_cube ha,Numbers.zeta_cube_integral ha,Z,hs.tsum_eq_zero_add,A_zero,zero_add]
  simp only [A_succ,H_nil]

theorem Z_three : (Z [3] : ℂ) = (Numbers.zetaThree : ℂ) := by
  change (Z [3] : ℂ) = riemannZeta 3
  simpa using Z_single (a := 3) (by decide)

theorem Z_double {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    Z [b,a] = Numbers.doubleZeta a b := by
  let f : ℕ → ℕ → ℝ := fun r s =>
    if r < s then 1 / ((r:ℝ)^a * (s:ℝ)^b) else 0
  have hf : Summable (Function.uncurry f) := by
    apply Summable.of_nonneg_of_le _ _
      ((Real.summable_one_div_nat_pow.mpr ha).mul_of_nonneg
        (Real.summable_one_div_nat_pow.mpr hb)
        (fun i => by dsimp; positivity) (fun i => by dsimp; positivity))
    · intro p
      simp only [Function.uncurry,f]
      split <;> positivity
    · intro p
      simp only [Function.uncurry,f,one_div_mul_one_div]
      split
      · exact le_rfl
      · positivity
  change (∑' s, A [b,a] s) = ∑' r, ∑' s, f r s
  refine Eq.trans ?_ hf.tsum_comm
  apply tsum_congr
  intro s
  have hcut : ∀ r ∉ range s, f r s = 0 := fun r hr => if_neg (mt mem_range.mpr hr)
  rw [tsum_eq_sum hcut,
    A,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [A_single (by omega : 0 < a),div_div]
  simp [f,mem_range.mp hr]

theorem Z_35 : (Z [5,3] : ℂ) = (Numbers.zeta35 : ℂ) :=
  congrArg Complex.ofReal (Z_double (a := 3) (b := 5) (by decide) (by decide))

end PeriodFactor.Harmonic
