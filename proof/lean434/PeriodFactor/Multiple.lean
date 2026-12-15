import PeriodFactor.Geometric
import PeriodFactor.Zeta
import Mathlib.Order.Interval.Finset.Fin

/-!
# Convergent multiple zeta values as effective numerical periods

An increasing sequence of positive denominators is uniquely encoded by its
positive increments. We write each increment as a natural number plus one.
The construction includes arbitrary depth and uses summability of this
nonnegative series. No regularization is used.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial

variable {d : ℕ}

/-- The summand at denominators a₀+1, a₀+a₁+2, … . -/
def mzvTerm (n : Fin d → ℕ) (a : Fin d → ℕ) : ℝ :=
  ∏ i, 1 / ((∑ j ∈ Finset.Iic i, (a j + 1 : ℕ) : ℕ) : ℝ) ^ n i

/-- The multiple zeta series, with the smaller denominator first. Use
`Summable (mzvTerm n)` for the convergence condition. -/
def mzv (n : Fin d → ℕ) : ℂ := ((∑' a, mzvTerm n a : ℝ) : ℂ)

namespace Multiple
variable (n : Fin d → ℕ)

/-- A block of nᵢ independent integration coordinates for each index i. -/
abbrev Block := Σ i : Fin d, Fin (n i)
abbrev Coord := Fin (Fintype.card (Block n))
def row (t : Coord n) := ((Fintype.equivFin (Block n)).symm t).1

def degree (a : Fin d → ℕ) (i : Fin d) : ℕ := i.val + ∑ j ∈ Finset.Iic i, a j

theorem degree_succ (a : Fin d → ℕ) (i : Fin d) :
    degree a i + 1 = ∑ j ∈ Finset.Iic i, (a j + 1) := by
  rw [degree, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Fin.card_Iic]
  omega

def tail {R : Type*} [CommMonoid R] (x : Coord n → R) (j : Fin d) : R :=
  ∏ t with j ≤ row n t, x t

def num {R : Type*} [CommMonoid R] (x : Coord n → R) : R :=
  ∏ t, x t ^ (row n t).val

def den {R : Type*} [CommRing R] (x : Coord n → R) : R :=
  ∏ j, (1 - tail n x j)

def kernel (x : Coord n → ℝ) : ℝ := num n x / den n x

def mono (a : Fin d → ℕ) (x : Coord n → ℝ) : ℝ := ∏ t, x t ^ degree a (row n t)

theorem split_mono (a : Fin d → ℕ) (x : Coord n → ℝ) :
    mono n a x = num n x * ∏ j, tail n x j ^ a j := by
  simp only [mono, degree, pow_add, Finset.prod_mul_distrib, num]
  congr 1
  simp only [tail, ← Finset.prod_pow, Finset.prod_filter]
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.prod_congr rfl
  intro t _
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_ite_mem_eq]
  simp only [Finset.mem_Iic]
  apply Finset.prod_congr rfl
  intro j _
  split <;> simp

theorem tail_mem (hn : ∀ i, 0 < n i) {x : Coord n → ℝ}
    (hx : x ∈ cube (Fintype.card (Block n))) (j : Fin d) :
    tail n x j ∈ Ioo (0:ℝ) 1 := by
  have H : ∀ t, x t ∈ Ioo (0 : ℝ) 1 := Set.mem_univ_pi.mp hx
  let u : Block n := ⟨j, ⟨0,hn j⟩⟩
  have hne : (Finset.univ.filter (fun t ↦ j ≤ row n t)).Nonempty := by
    refine ⟨Fintype.equivFin (Block n) u, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [row,u]⟩
  refine ⟨Finset.prod_pos (fun t _ ↦ (H t).1), ?_⟩
  simpa only [Finset.prod_const_one, tail] using Finset.prod_lt_prod_of_nonempty₀
    (f := x) (g := fun _ ↦ 1) (fun t _ ↦ (H t).1) (fun t _ ↦ (H t).2) hne

theorem groupRows (f : Fin d → ℝ) :
    (∏ t, f (row n t)) = ∏ i, f i ^ n i := by
  rw [← (Fintype.equivFin (Block n)).prod_comp, Fintype.prod_sigma]
  simp [row]

theorem moment (a : Fin d → ℕ) :
    IntegrableOn (mono n a) (cube (Fintype.card (Block n))) ∧
    (∫ x in cube (Fintype.card (Block n)), mono n a x) = mzvTerm n a := by
  have hr : (volume : Measure (Coord n → ℝ)).restrict (cube (Fintype.card (Block n))) =
      Measure.pi (fun _ : Coord n ↦ volume.restrict (Ioo (0 : ℝ) 1)) :=
    Measure.restrict_pi_pi (fun _ : Coord n ↦ volume) (fun _ ↦ Ioo 0 1)
  simp only [IntegrableOn, hr, mono]
  constructor
  · apply Integrable.fintype_prod (f := fun t ↦ fun y : ℝ ↦ y ^ degree a (row n t))
    intro t
    exact ((continuous_id.pow _).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · rw [integral_fintype_prod_eq_prod (E := fun _ : Coord n ↦ ℝ)
      (fun t ↦ fun y : ℝ ↦ y ^ degree a (row n t))]
    rw [groupRows n (fun i ↦ ∫ y : ℝ in Ioo 0 1, y ^ degree a i)]
    simp only [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow, mzvTerm, ← degree_succ]
    simp

theorem kernel_expansion (hn : ∀ i, 0 < n i) {x : Coord n → ℝ}
    (hx : x ∈ cube (Fintype.card (Block n))) :
    kernel n x = ∑' a : Fin d → ℕ, mono n a x := by
  simp only [kernel, den, div_eq_mul_inv, ← Finset.prod_inv_distrib,
    split_mono, tsum_mul_left, multi_geom (tail_mem n hn hx)]

theorem moment_pos (a : Fin d → ℕ) : 0 < mzvTerm n a := by
  unfold mzvTerm
  simp only [← degree_succ]
  exact Finset.prod_pos fun i _ ↦ by positivity

theorem kernel_integral (hn : ∀ i, 0 < n i) (hs : Summable (mzvTerm n)) :
    (∫ x in cube (Fintype.card (Block n)), kernel n x) = ∑' a, mzvTerm n a := by
  let S := cube (Fintype.card (Block n))
  have hm : MeasurableSet S := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioo)
  have hi : ∀ a, Integrable (mono n a) (volume.restrict S) := fun a ↦ (moment n a).1
  have hsum : Summable (fun a ↦ ∫ x in S, ‖mono n a x‖) := by
    apply hs.congr
    intro a
    rw [← (moment n a).2]
    apply setIntegral_congr_fun hm
    intro x hx
    have H : ∀ t, x t ∈ Ioo (0 : ℝ) 1 := Set.mem_univ_pi.mp hx
    exact (Real.norm_of_nonneg (Finset.prod_nonneg fun t _ ↦ pow_nonneg (H t).1.le _)).symm
  calc
    _ = ∫ x in S, ∑' a, mono n a x := by
      apply setIntegral_congr_fun hm
      exact fun _ hx ↦ kernel_expansion n hn hx
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hi hsum]
      exact tsum_congr fun a ↦ (moment n a).2

theorem kernel_integrable (hn : ∀ i, 0 < n i) (hs : Summable (mzvTerm n)) :
    IntegrableOn (kernel n) (cube (Fintype.card (Block n))) := by
  by_contra h
  have hpos : 0 < ∫ x in cube (Fintype.card (Block n)), kernel n x := by
    rw [kernel_integral n hn hs]
    exact hs.tsum_pos (fun a ↦ (moment_pos n a).le) 0 (moment_pos n 0)
  exact hpos.ne' (integral_undef h)

theorem kernel_mem (hn : ∀ i, 0 < n i) (hs : Summable (mzvTerm n)) :
    ((∫ x in cube (Fintype.card (Block n)), kernel n x : ℝ) : ℂ) ∈ P := by
  let p : MvPolynomial (Coord n) ℚ := num n X
  let q : MvPolynomial (Coord n) ℚ := den n X
  have hq (x : Coord n → ℝ) : aeval x q = den n x := by
    simp only [q, den, tail, map_prod, map_sub, map_one, aeval_X]
  have hp (x : Coord n → ℝ) : aeval x p = num n x := by
    simp only [p, num, map_prod, map_pow, aeval_X]
  have hne : ∀ x ∈ cube (Fintype.card (Block n)), aeval x q ≠ 0 := by
    intro x hx
    rw [hq]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (sub_pos.mpr (tail_mem n hn hx j).2).ne'
  have he : (fun x : Coord n → ℝ ↦ aeval x p / aeval x q) = kernel n := by
    funext x
    rw [hp, hq]
    rfl
  have hmem := integral_mem (semi_cube (Fintype.card (Block n))) p q hne
    (by rw [he]; exact kernel_integrable n hn hs)
  rw [he] at hmem
  exact hmem

end Multiple

/-- Every convergent multiple zeta value with positive integer exponents
belongs to the effective numerical period algebra. -/
theorem mzv_mem {n : Fin d → ℕ} (h : ∀ i, 0 < n i) (hs : Summable (mzvTerm n)) :
    mzv n ∈ P := by
  rw [mzv, ← Multiple.kernel_integral n h hs]
  exact Multiple.kernel_mem n h hs

end PeriodFactor.Numbers
