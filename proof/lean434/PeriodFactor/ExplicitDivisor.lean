import PeriodFactor.Lemniscate
import PeriodFactor.LemniscateVolume
import PeriodFactor.BoundedFactors
import PeriodFactor.Galois

/-!
# Exact divisors from pairs of radical moments

The first element is a positive real integral, and the second is another
such integral times an explicit nonzero algebraic scalar. Both are in the
effective period algebra. Increasing the exponent by d exchanges the two
classes up to units. When d divides n+1 the pair includes a unit.
-/

noncomputable section
namespace PeriodFactor.Numbers
open MeasureTheory
open scoped Real

def radicalA (d n : ℕ) (hd : 0 < d) : P :=
  ⟨_,radical_moment_mem n (2*d) (by omega) (superelliptic_integrable _ _ (by omega))⟩

def radicalScale (d n : ℕ) : k := 4 * (d:k) * (n+1) * Galois.i

def radicalB (d n : ℕ) (hd : 0 < d) : P :=
  algebraMap k P (radicalScale d n) * radicalA d (n+d) hd

theorem coe_radicalA (d n : ℕ) (hd : 0 < d) : (radicalA d n hd : ℂ) =
    ((∫ x in (0:ℝ)..1, x^n / Real.sqrt (1-x^(2*d)) : ℝ) : ℂ) := rfl

theorem coe_radicalScale (d n : ℕ) :
    Galois.inclusion (radicalScale d n) = 4 * (d:ℂ) * (n+1) * Complex.I := by
  simp only [radicalScale,map_mul,map_ofNat,map_add,map_one,map_natCast]
  rfl

theorem coe_radicalB (d n : ℕ) (hd : 0 < d) : (radicalB d n hd : ℂ) =
    (4 * (d:ℂ) * (n+1) * Complex.I) *
    ((∫ x in (0:ℝ)..1, x^(n+d) / Real.sqrt (1-x^(2*d)) : ℝ) : ℂ) := by
  rw [← coe_radicalScale]
  rfl

theorem radicalScale_unit (d n : ℕ) (hd : 0 < d) :
    IsUnit (algebraMap k P (radicalScale d n)) := by
  apply IsUnit.map
  apply isUnit_iff_ne_zero.mpr
  apply (map_ne_zero_iff Galois.inclusion Galois.inclusion.injective).mp
  rw [coe_radicalScale]
  have h : (n:ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Nat.cast_ne_zero.mpr hd.ne')) h) Complex.I_ne_zero

theorem radical_product (d n : ℕ) (hd : 0 < d) :
    radicalA d n hd * radicalB d n hd = tau := by
  apply Subtype.ext
  change (radicalA d n hd : ℂ) * (radicalB d n hd : ℂ) = (tau : ℂ)
  rw [coe_radicalA,coe_radicalB,mul_left_comm,← Complex.ofReal_mul,
    superelliptic_product d n hd,coe_tau]
  have h : (n:ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp
  norm_num

theorem radicalA_ne_zero (d n : ℕ) (hd : 0 < d) : radicalA d n hd ≠ 0 :=
  left_ne_zero_of_mul ((radical_product d n hd).symm ▸ tau_ne_zero :
    radicalA d n hd * radicalB d n hd ≠ 0)

theorem radicalB_ne_zero (d n : ℕ) (hd : 0 < d) : radicalB d n hd ≠ 0 :=
  right_ne_zero_of_mul ((radical_product d n hd).symm ▸ tau_ne_zero :
    radicalA d n hd * radicalB d n hd ≠ 0)

theorem radicalA_dvd (d n : ℕ) (hd : 0 < d) : radicalA d n hd ∣ tau :=
  ⟨radicalB d n hd,(radical_product d n hd).symm⟩

theorem radicalB_dvd (d n : ℕ) (hd : 0 < d) : radicalB d n hd ∣ tau :=
  ⟨radicalA d n hd,(radical_product d n hd).symm.trans (mul_comm _ _)⟩

theorem radical_atoms (d n : ℕ) (hd : 0 < d) (h : FactorBound tau 2)
    (ha : ¬ IsUnit (radicalA d n hd)) (hb : ¬ IsUnit (radicalB d n hd)) :
    Irreducible (radicalA d n hd) ∧ Irreducible (radicalB d n hd) :=
  h.two (radical_product d n hd).symm ha hb

/-- Shifting n by d exchanges the two factors up to explicit units. -/
theorem radical_swap (d n : ℕ) (hd : 0 < d) :
    Associated (radicalB d n hd) (radicalA d (n+d) hd) ∧
    Associated (radicalB d (n+d) hd) (radicalA d n hd) := by
  have he : radicalB d (n+d) hd = algebraMap k P (radicalScale d n) * radicalA d n hd := by
    apply mul_left_cancel₀ (radicalA_ne_zero d (n+d) hd)
    rw [radical_product,← radical_product d n hd]
    unfold radicalB
    ring
  rw [he]
  exact ⟨associated_unit_mul_left _ _ (radicalScale_unit d n hd),
    associated_unit_mul_left _ _ (radicalScale_unit d n hd)⟩

theorem radical_exact (d : ℕ) (hd : 0 < d) :
    (radicalA d (2*d-1) hd : ℂ) = 1 / (d : ℂ) := by
  have hd' : 0 < 2*d := by omega
  have hn := (Nat.cast_pos (α := ℝ)).mpr hd'
  have hg := (Real.Gamma_pos_of_pos (show 0 < (1:ℝ)/2 by norm_num)).ne'
  rw [coe_radicalA,superelliptic_beta _ _ hd',Nat.cast_pred hd',sub_add_cancel,div_self hn.ne',
    Real.Gamma_one,add_comm (1:ℝ),Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0)]
  have he : 1 * Real.Gamma (1/2) / (1/2 * Real.Gamma (1/2)) / ((2*d:ℕ):ℝ) = 1/d := by
    push_cast
    field_simp
  rw [he,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one]

theorem radicalB_terminal_unit (d : ℕ) (hd : 0 < d) :
    IsUnit (radicalB d (d-1) hd) := by
  apply (radical_swap d (d-1) hd).1.isUnit_iff.mpr
  rw [show d-1+d = 2*d-1 by omega]
  apply IsUnit.of_mul_eq_one (d:P)
  have hi : Function.Injective P.val := fun _ _ h => Subtype.ext h
  apply hi
  rw [map_mul,map_one,map_natCast]
  change (radicalA d (2*d-1) hd : ℂ) * (d:ℂ) = 1
  rw [radical_exact d hd,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- This entire family of exponents is unsuitable for obtaining pairs
of nonunit divisors. No conjecture on the unit group is used. -/
theorem radical_unit_of_dvd (d n : ℕ) (hd : 0 < d) (h : d ∣ n+1) :
    IsUnit (radicalA d n hd) ∨ IsUnit (radicalB d n hd) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := Nat.le_of_dvd (by omega) h
    by_cases he : n = d-1
    · rw [he]
      exact Or.inr (radicalB_terminal_unit d hd)
    have hn' : d ≤ n := by omega
    have hl : d ∣ n-d+1 := by
      rw [show n-d+1 = n+1-d by omega]
      exact Nat.dvd_sub h dvd_rfl
    obtain ⟨ha,hb⟩ := radical_swap d (n-d) hd
    rw [Nat.sub_add_cancel hn'] at ha hb
    rcases ih (n-d) (by omega) hl with hu|hu
    · exact Or.inr (hb.isUnit_iff.mpr hu)
    · exact Or.inl (ha.isUnit_iff.mp hu)

/-- In the circular case the second factor is exactly 4i and is a unit. -/
theorem radical_circle :
    (radicalB 1 0 (by decide) : ℂ) = 4 * Complex.I ∧ IsUnit (radicalB 1 0 (by decide)) := by
  refine ⟨?_,radicalB_terminal_unit 1 (by decide)⟩
  change Galois.inclusion (radicalScale 1 0) * (radicalA 1 (2*1-1) (by decide) : ℂ) = _
  rw [coe_radicalScale,radical_exact]
  norm_num

end PeriodFactor.Numbers
