module

public import PeriodFactor.SignFunctions
public import PeriodFactor.AlgebraicRoot

@[expose] public section


/-!
# Evaluation through one algebraic number

Replace the finitely many algebraic coefficients by rational polynomials
in a shared primitive element. The remaining variables are the coordinate
functions in the ring used for sign computations.
-/
noncomputable section
namespace PeriodFactor.Numbers.Sturm
open KZ

private def constantRat (n : ℕ) : ℚ →+* ↥(D n) :=
  ((Pi.constRingHom (Fin n → ℝ) ℝ).comp (algebraMap ℚ ℝ)).codRestrict (D n) (rat n)

/-- Rational polynomials lift to constant coefficient functions. -/
theorem lift_rational (n : ℕ) (p : Polynomial ℚ) :
    ∃ q : Polynomial ↥(D n), ∀ x, q.map (atPt x) = p.map (algebraMap ℚ ℝ) := by
  refine ⟨p.map (constantRat n), fun x => ?_⟩
  have e : (atPt x).comp (constantRat n) = algebraMap ℚ ℝ := RingHom.ext fun _ => rfl
  rw [Polynomial.map_map, e]

/-- The given polynomial is obtained by specializing a single univariate
polynomial after pointwise evaluation of its coefficient functions. -/
theorem lift_polynomial {n : ℕ} (p : MvPolynomial (Fin n) realAlg) :
    ∃ (r : ℝ) (g : Polynomial ↥(D n)), IsAlgebraic ℚ r ∧
      ∀ x, (g.map (atPt x)).eval r = (MvPolynomial.aeval x p : ℝ) := by
  classical
  obtain ⟨r, hr, hc⟩ := primitive p
  have aux (d : Fin n →₀ ℕ) : ∃ q : Polynomial ↥(D n),
      d ∈ p.support → ∀ x, (q.map (atPt x)).eval r = ((p.coeff d : realAlg) : ℝ) := by
    by_cases h : d ∈ p.support
    · obtain ⟨q, hq⟩ := hc _ (MvPolynomial.mem_coeffs_iff.mpr ⟨d,h,rfl⟩)
      obtain ⟨q', hq'⟩ := lift_rational n q
      exact ⟨q', fun _ x => by rw [hq', hq]⟩
    · exact ⟨0, fun hd => (h hd).elim⟩
  choose q hq using aux
  let z : Fin n → ↥(D n) := fun i => ⟨_, coord i⟩
  let f := fun d : Fin n →₀ ℕ => q d * Polynomial.C (d.prod fun i e => z i ^ e)
  refine ⟨r, ∑ d ∈ p.support, f d, hr, fun x => ?_⟩
  change ((Polynomial.evalRingHom r).comp (Polynomial.mapRingHom (atPt x)))
      (∑ d ∈ p.support, f d) = _
  rw [map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  change ((f d).map (atPt x)).eval r = _
  unfold f
  rw [MvPolynomial.aeval_monomial, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_C, hq d hd]
  simp only [Finsupp.prod, map_prod, map_pow]
  rfl

end PeriodFactor.Numbers.Sturm
