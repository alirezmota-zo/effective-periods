import PeriodFactor.Independent
import PeriodFactor.Automorphism
import PeriodFactor.CMFieldLabels
import PeriodFactor.GaloisEuler
import PeriodFactor.LocalizedLaw
import PeriodFactor.Subfamily

/-!
# A comparison criterion with a single coordinate variation

Here the weights of the input periods range over actual CM number fields.
Finite dependence for general eigenvectors can use arbitrary algebraic
numbers. It suffices to test two values at a time for orbit closure.

All arithmetic assumptions are displayed. This module does not provide
the paths, construct a CM eigenperiod or produce the variation on integrals.
-/
noncomputable section
namespace PeriodFactor.Numbers
open CM Galois NumberField Polynomial
variable {D I Ω σ ρ : Type} [CommRing D] [IsDomain D] [CharZero D]
    [CommRing Ω] [Algebra k Ω] [IsDomain Ω]

/-- Tests on actual numbers. No invariant-space or projection data. -/
structure Arithmetic (D I : Type) [CommRing D] where
  j : P →+* D
  inj : Function.Injective j
  U : I → P →+* Polynomial P
  start : ∀ i a, (U i a).eval 0 = a
  fixed : FixedBy U tau
  H : Γ → P →+* Polynomial D
  along : ∀ γ a, (H γ a).eval 1 = j a
  tate : ∀ γ, H γ tau = monomial 1 (j tau)
  types : ∀ K : IntermediateField ℚ k, NumberField K → IsCMField K →
    ∀ m : Places K → ℕ, Weight placeConj 1 m →
      ∃ a : P, a ≠ 0 ∧ FixedBy U a ∧ ∀ γ, H γ a = monomial (m (restrict K γ)) (j a)
  finite : ∀ a : P, a ≠ 0 → FixedBy U a → (∀ γ, ∃ d, EigenAt j H a γ d) →
    FiniteInputs (fun γ => (H γ a).natDegree)
  euler : ∀ a : P, FixedBy U a → (∀ γ, ∃ d, EigenAt j H a γ d) → EulerPairs H a
  orbit : ∀ (a b : P), (genericPoint a, genericPoint b) ∈
    closure {p : ℂ × ℂ | ∃ g, Reach P.val j U H g ∧ (g a, g b) = p}

namespace Arithmetic
variable (R : Arithmetic D I)

theorem degrees {a : P} (hu : FixedBy R.U a)
    (he : ∀ γ, ∃ d, EigenAt R.j R.H a γ d) : ok (fun γ => (R.H γ a).natDegree) := by
  by_cases hz : a = 0
  · simpa [hz] using const_ok 0
  have h (γ : Γ) : R.H γ a = monomial (R.H γ a).natDegree (R.j a) := by
    obtain ⟨d,hd⟩ := he γ
    unfold EigenAt at hd
    rw [hd,natDegree_monomial_eq _ ((map_ne_zero_iff _ R.inj).mpr hz)]
  exact (ok_weight_of_euler R.inj hz h (R.finite a hz hu he) (R.euler a hu he)).1

def paths : Paths k D I Γ tau where
  c := c
  invol := invol
  e := e
  orient := orient
  ok := ok
  const_ok := const_ok
  add_ok := add_ok
  sub_ok := sub_ok
  layer_ok := layer_ok
  U := R.U
  at_zero := R.start
  fix_tate := R.fixed
  ι := R.j
  embedding := R.inj
  T := R.H
  at_one := R.along
  nz_tau := tau_ne_zero
  scale_tau := R.tate
  types := by
    intro n h hw
    obtain ⟨K,hK,hm,m,hmw,rfl⟩ := (ok_weight_iff_CM _ _).mp ⟨h,hw⟩
    exact R.types K hK hm m hmw
  separate := ratioTest_of_generic_pair R.orbit
  finite_degrees := R.degrees
  paired := by
    intro a hu he γ δ
    simpa only [one_mul,conjK_embed,embed_lift] using
      R.euler a hu he 1 (liftΓ γ) (liftΓ δ)

/-- This intermediate conclusion does not require any auxiliary localized
curve or any translation in the zeta/logarithm coordinates. -/
theorem divisors (a : P) (r : ℕ) :
    a ∣ tau^r ↔ ∃ (w : ℕ) (n : Γ → ℕ) (u : kˣ), ok n ∧ Weight c w n ∧
      (∀ γ, n γ ≤ r) ∧ a = algebraMap k P ↑u * R.paths.μ n :=
  R.paths.classify

end Arithmetic

/-- All translation data come from one variation on the integral generators.
The smaller algebra is required to be a subfamily in this version. -/
structure AdaptedVariation (σ ρ : Type) where
  y : σ → P
  small : ρ ↪ σ
  V : IntegralVariation y
  image_full : (P.val.comp (present k tau y)).range = iterated
  image_small : (P.val.comp (present k tau (y ∘ small))).range = zetaLog
  names : Named (y ∘ small)

/-- The three primality conclusions do not require the arithmetic paths
or even either image equality. -/
theorem prime_of_variation {y : σ → P} (V : IntegralVariation y) (hn : Named y) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo := by
  have hp : ∀ a ∈ Set.range y, Prime a := by
    rintro _ ⟨i,rfl⟩
    exact V.pencil.transport.prime_coord i
  exact ⟨hp _ hn.1,hp _ hn.2.1,hp _ hn.2.2⟩

theorem target_of_arithmetic (R : Arithmetic D I) (M : Curve.LocalCurve k Ω tau)
    (Q : AdaptedVariation σ ρ) : Target :=
  target_of_localized R.paths rfl rfl M (Q.V.subfamily Q.small Q.image_small)
    Q.names (Q.V.coordinates Q.image_full)

end PeriodFactor.Numbers
