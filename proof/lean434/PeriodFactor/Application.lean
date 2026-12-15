import PeriodFactor.Numerical
import PeriodFactor.Adapted
import PeriodFactor.Direct
import PeriodFactor.Normalize
import PeriodFactor.Galois
import PeriodFactor.Identify
import PeriodFactor.Criterion

/-!
# Arithmetic input and conclusions in the numerical ring

The integral-defined ring and the smaller complex subalgebra are fixed.
The remaining premises are a system of polynomial actions on these numbers,
one projection and suitable coordinates. No functions are postulated as
global constants. Constructing the terms in the premises is the unresolved
arithmetic comparison problem in this project.
-/

noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial

/-- Logs of algebraic numbers (every branch), 2πi, and all admissible
multiple zeta values. Indices use increasing denominators. -/
def zetaLogValues : Set ℂ := {v | v = (tau : ℂ) ∨ IsAlgebraic ℚ (Complex.exp v) ∨
  ∃ (d : ℕ) (n : Fin (d+1) → ℕ), (∀ i, 0 < n i) ∧ 1 < n (Fin.last d) ∧ v = mzv n}

def zetaLog : Subalgebra k ℂ := Algebra.adjoin k zetaLogValues

/-- No geometric comparison input is used for the inclusion. -/
theorem zetaLog_le : zetaLog ≤ P := by
  apply Algebra.adjoin_le
  rintro v (rfl | h | ⟨d,n,hp,hℓ,rfl⟩)
  · exact tau_mem
  · exact branch_mem h rfl
  · exact admissible_mzv_mem hp hℓ

theorem named_mem :
    (zetaThree : ℂ) ∈ zetaLog ∧ (zeta35 : ℂ) ∈ zetaLog ∧ (logTwo : ℂ) ∈ zetaLog := by
  refine ⟨Algebra.subset_adjoin (s := zetaLogValues) (Or.inr (Or.inr
    ⟨0, ![3],?_,by decide,zetaThree_eq_mzv⟩)),
    Algebra.subset_adjoin (s := zetaLogValues) (Or.inr (Or.inr
    ⟨1, ![3,5],?_,by decide,zeta35_eq_mzv⟩)),
    Algebra.subset_adjoin (s := zetaLogValues) (Or.inr (Or.inl ?_))⟩
  · decide
  · decide
  · rw [coe_logTwo,Complex.exp_log (by norm_num : (2:ℂ) ≠ 0)]
    simpa using (isAlgebraic_rat ℚ (A := ℂ) 2)

open Galois (Γ)
variable {σ D I : Type} [Field D] [Algebra k D] {B : Subalgebra k ℂ}

/-- These are data to be constructed on the numerical ring. The coefficient
field D can contain a scalar extension of the comparison representation.
The labels are required to have the specific Galois index and finite dependence
defined in Galois.lean, not an arbitrary collection of weights. -/
structure Actions (D I : Type) [Field D] [Algebra k D] where
  F : CM.Torus k D I Γ tau
  complex_conj : F.c = Galois.c
  finite_dependence : F.ok = Galois.ok
  scalar : ∀ c : k, F.ι (algebraMap k P c) = algebraMap k D c
  projection : Projection k tau F.ι (F.T Galois.inclusion)

/-- Translation in an arbitrary family of coordinates, including its inverse,
together with the assertion that these coordinates and τ generate exactly B. -/
structure Coordinates (B : Subalgebra k ℂ) (σ : Type) where
  y : σ → P
  T : Transport y
  fixed : ∀ c : k, T.rev (algebraMap k P c) = C (algebraMap k P c)
  fixed_tau : T.rev tau = C tau
  image_eq : (P.val.comp (present k tau y)).range = B

namespace Actions
variable (H : Actions D I)

theorem pairs : H.F.system.TwoPairs := by
  change ∃ u v, H.F.ok u ∧ CM.Weight H.F.c 1 u ∧ H.F.ok v ∧
    CM.Weight H.F.c 1 v ∧ u ≠ v ∧ u ≠ (fun x => 1 - v x)
  rw [H.finite_dependence,H.complex_conj]
  exact Galois.twoPairs

include H in
theorem line : ∃ ι : Type, Nonempty (Line k D ι tau) := by
  let R := H.projection
  obtain ⟨ι,b,d,hd,hb,hm⟩ := adapted_basis R.U R.monotone
  refine ⟨ι,R.line_exists b d hd hb hm
    ((map_ne_zero_iff H.F.ι H.F.embedding).mpr tau_ne_zero) (H.F.at_one _) ?_ ?_⟩
  · rw [H.F.scale_assoc (H.F.const_ok 1) (w := 2) (fun _ => rfl) H.F.tate,
        Polynomial.C_mul_X_eq_monomial]
  · intro c
    by_cases h : c = 0
    · simp [h]
    rw [H.F.unit_constant _ ((isUnit_iff_ne_zero.mpr h).map _),H.scalar]

/-- Coordinate changes, pole orders and the CM actions produce the
prime-ideal test, rather than assuming that test on numerical ideals. -/
theorem law (Q : Coordinates B σ) : NumericalLaw B H.F.system Q.y := by
  obtain ⟨ι,⟨L⟩⟩ := H.line
  let Hs : Scaling k D ι (present k tau Q.y).toRingHom (X none) := {
    basis := L.b
    F := L.lift Q.T
    base := L.lift_present Q.T Q.fixed Q.fixed_tau
    expand := fun a => by
      obtain ⟨s,p,_,ha,hg⟩ := L.expand_all Q.T Q.fixed Q.fixed_tau a
      exact ⟨s,L.reconstruct Q.T,p,L.d,ha,hg⟩
    split := Detection.direct_split H.F Q.T Q.fixed Q.fixed_tau }
  exact numerical_of_actions (B := B) ⟨Q.y,Q.T,Q.fixed,Q.fixed_tau,Hs,Q.image_eq⟩ H.F

/-- A proper nonunit divisor of the numerical Tate period, conditional on the
actions, has a unique type label. It is irreducible and fails primality. -/
theorem proper {a : P} (ha : a ∣ tau) (hu : ¬ IsUnit a) (hne : ¬ Associated a tau) :
    Irreducible a ∧ ¬ Prime a ∧
    ∃! n, Galois.ok n ∧ CM.Weight Galois.c 1 n ∧ Associated a (H.F.μ n) := by
  obtain ⟨n,hn,hw,h⟩ := H.F.system.proper_iff.mp ⟨ha,hu,hne⟩
  have hd : a ∣ tau^1 := by simpa using ha
  refine ⟨(H.F.system.irr_type_iff hd).mpr ⟨n,hn,hw,h⟩,
    H.F.system.not_prime hd H.pairs,?_⟩
  rw [← H.finite_dependence,← H.complex_conj]
  refine ⟨n,⟨hn,hw,h⟩,?_⟩
  rintro m ⟨hm,hmw,hma⟩
  exact H.F.injective hm hmw hn hw (hma.symm.trans h)

/-- Numerical conclusion for the zeta/logarithm algebra and a second specified
algebra. The examples require the three named entries among the coordinates. -/
theorem principal (Q : Coordinates zetaLog σ) (hn : Named Q.y)
    {σ' : Type} (Q' : Coordinates B σ') :
    NumericalLaw zetaLog H.F.system Q.y ∧ NumericalLaw B H.F.system Q'.y ∧
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ TwentyTwo :=
  ⟨H.law Q, H.law Q', named_of_actions Q.T hn H.F⟩

end Actions
end PeriodFactor.Numbers
