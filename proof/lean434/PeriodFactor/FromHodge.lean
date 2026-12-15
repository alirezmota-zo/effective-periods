import PeriodFactor.SingleCurve
import PeriodFactor.HodgeLabels
import PeriodFactor.FilteredMotion

/-!
# One family of maps for both Hodge tasks
-/
noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial

theorem target_of_hodge {I : Type} (D : HodgeData I) (Q : MixedCoordinates) : Target := by
  let i := D.dir Galois.inclusion
  apply target_of_curve D.weights Q (D.H i) (D.one i)
  rw [D.tate,← Polynomial.C_mul_X_pow_eq_monomial,pow_one]

theorem target_of_filtered {I σ ρ : Type} (D : HodgeData I) {y : σ → P} (small : ρ ↪ σ)
    (H : FilteredMotion.CoordinateTests k y tau)
    (full : (P.val.comp (present k tau y)).range = iterated)
    (part : (P.val.comp (present k tau (y ∘ small))).range = zetaLog)
    (names : Named (y ∘ small)) : Target :=
  target_of_hodge D (mixed_of_filtered small H full part names)

end PeriodFactor.Numbers
