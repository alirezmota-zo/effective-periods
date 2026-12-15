import PeriodFactor.Arithmetic
import PeriodFactor.Compatible
import PeriodFactor.CurveDescent

/-!
# An arithmetic criterion for the numerical theorem

The auxiliary projection, simultaneous eigenspace decomposition,
multiplication table of CM periods, inverse translations and global
choices of first-order solutions are absent from this criterion.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Galois Curve LocalizedContraction
variable {D I Ω σ ρ Y : Type} [CommRing D] [IsDomain D] [CharZero D] [Algebra k D]
    [CommRing Ω] [Algebra k Ω] [IsDomain Ω]

structure TangentTests (σ ρ Y : Type) where
  y : σ → P
  small : ρ ↪ σ
  responses : Responses y Y
  solve : responses.FiniteSolvable
  image_full : (P.val.comp (present k tau y)).range = iterated
  image_small : (P.val.comp (present k tau (y ∘ small))).range = zetaLog
  names : Named (y ∘ small)

def TangentTests.adapted (Q : TangentTests σ ρ Y) : AdaptedVariation σ ρ where
  y := Q.y
  small := Q.small
  V := Q.responses.variation Q.solve
  image_full := Q.image_full
  image_small := Q.image_small
  names := Q.names

theorem primes_of_finite_relations {y : σ → P} (R : Responses y Y)
    (hs : R.FiniteSolvable) (hn : Named y) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo :=
  prime_of_variation (R.variation hs) hn

theorem target_of_finite_tests (R : Arithmetic D I) (Q : TangentTests σ ρ Y)
    (e : Over k Ω tau →ₐ[k] D) (he : Function.Injective e)
    (hj : ∀ a, R.j a = e (j k Ω tau a))
    (hH : ∀ a : P, (a : ℂ) ∈ generators → ∃ s : Finset k,
      (R.H inclusion a).natDegree < s.card ∧ ∀ x ∈ s,
      (R.H inclusion a).eval (algebraMap k D x) ∈ Set.range e) : Target :=
  target_of_arithmetic R (localCurveOfFiniteTests R.paths e he hj hH) Q.adapted


/-- Work in any presentation D of the scalar extension of P[1/τ].
There is no additional requirement about a projection or evaluations. -/
theorem target_over_localization (R : Arithmetic D I) (e : Over k Ω tau ≃ₐ[k] D)
    (hj : ∀ a, R.j a = e (j k Ω tau a)) (Q : TangentTests σ ρ Y) : Target := by
  refine target_of_arithmetic R (Ω := Ω) ?_ Q.adapted
  refine localCurveOfIntegralEvaluations R.paths e.toAlgHom e.injective hj ?_
  exact fun _ _ => ⟨Set.univ,Set.infinite_univ,fun _ _ => e.surjective _⟩

/-- A sufficient criterion. No witness to this proposition is given. -/
def LocalComparison : Prop :=
  ∃ (Ω D I σ ρ Y : Type) (_ : CommRing Ω) (_ : Algebra k Ω) (_ : IsDomain Ω)
      (_ : CommRing D) (_ : IsDomain D) (_ : CharZero D) (_ : Algebra k D),
    (∃ (R : Arithmetic D I) (e : Over k Ω tau ≃ₐ[k] D), ∀ a, R.j a = e (j k Ω tau a)) ∧
    Nonempty (TangentTests σ ρ Y)

theorem target_of_local_comparison : LocalComparison → Target := by
  rintro ⟨Ω,D,I,σ,ρ,Y,hΩ,hk,hO,hD,hd,hchar,halg,⟨R,e,hj⟩,⟨Q⟩⟩
  exact target_over_localization R e hj Q

end PeriodFactor.Numbers
