import PeriodFactor.Admissible
import PeriodFactor.Double

/-!
# Matching the standard numerical series to the increasing-index family

The first two depths are identified by exact changes of series index.
-/
noncomputable section
namespace PeriodFactor.Numbers

theorem zeta_eq_mzv {n : ℕ} (hn : 1 < n) :
    riemannZeta (n : ℂ) = mzv ![n] := by
  rw [zeta_cube hn, zeta_cube_integral hn, mzv]
  congr 1
  rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq (mzvTerm ![n])]
  apply tsum_congr
  intro r
  have h : Finset.Iic (0 : Fin 1) = {0} := by decide
  simp only [mzvTerm, Fin.prod_univ_one, h, Finset.sum_singleton, Matrix.cons_val_zero,
    Nat.cast_add, Nat.cast_one]
  rfl

theorem doubleZeta_eq_mzv {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    (doubleZeta a b : ℂ) = mzv ![a,b] := by
  rw [Double.series ha hb, mzv]
  congr 1
  rw [← (finTwoArrowEquiv ℕ).symm.tsum_eq (mzvTerm ![a,b])]
  apply tsum_congr
  intro p
  have h₀ : Finset.Iic (0 : Fin 2) = {0} := by decide
  have h₁ : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
  simp only [mzvTerm, Double.term, Fin.prod_univ_two, h₀, h₁, Finset.sum_singleton,
    Fin.sum_univ_two, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_add, Nat.cast_one]
  rw [show (p.1 : ℝ) + p.2 + 1 + 1 = p.1 + 1 + (p.2 + 1) by ring]

theorem zetaThree_eq_mzv : (zetaThree : ℂ) = mzv ![3] := by
  change riemannZeta 3 = _
  simpa using zeta_eq_mzv (n := 3) (by decide)

theorem zeta35_eq_mzv : (zeta35 : ℂ) = mzv ![3,5] :=
  doubleZeta_eq_mzv (a := 3) (b := 5) (by decide) (by decide)

end PeriodFactor.Numbers
