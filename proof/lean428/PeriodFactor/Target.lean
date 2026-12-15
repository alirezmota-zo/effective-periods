import PeriodFactor.Application
import PeriodFactor.Segment
import PeriodFactor.Contract

/-!
# The numerical target and the proved implication

The main theorem is conditional. The definitions of the target, the two
subalgebras, the integrals, and the shape of their divisors do not contain
postulated proofs. In particular, 'Target' is a proposition, not an assertion
that it has been proved unconditionally.
-/

noncomputable section
namespace PeriodFactor.Numbers
open MeasureTheory MvPolynomial
open Galois (Γ)

/-- Straight-segment words that converge absolutely. All endpoints and letters
are complex algebraic numbers. This presentation does not define regularization
by limits or identify arbitrary paths with words in these generators. -/
def segmentValues : Set ℂ := {v | ∃ (d : ℕ) (a b : ℂ) (w : Fin d → ℂ),
    IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b ∧ a ≠ b ∧ (∀ i, IsAlgebraic ℚ (w i)) ∧
    (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w i) ∧
    IntegrableOn (segmentKernel a b w) (simplex d 0 1) ∧ v = segmentValue a b w}

def iterated : Subalgebra k ℂ := Algebra.adjoin k (zetaLogValues ∪ segmentValues)

theorem zetaLog_le_iterated : zetaLog ≤ iterated :=
  Algebra.adjoin_mono Set.subset_union_left

theorem iterated_le : iterated ≤ P := by
  apply Algebra.adjoin_le
  rintro v (hz | ⟨d,a,b,w,ha,hb,hab,hw,hn,hi,rfl⟩)
  · exact zetaLog_le (Algebra.subset_adjoin hz)
  · exact segment_mem ha hb hab hw hn hi

/-- Structural assertion purely about numbers. The polynomial coordinates
refer to actual entries of P and the subalgebras live in ℂ. -/
def Target : Prop :=
  ∃ (σ σ' : Type) (S : CM.System tau Γ) (y : σ → P) (y' : σ' → P),
     S.ok = Galois.ok ∧ S.c = Galois.c ∧
     NumericalLaw zetaLog S y ∧ NumericalLaw iterated S y' ∧
     (∀ (a : P) (m : ℕ), a ∣ tau ^ m → ¬ Prime a) ∧
     (∀ a : P, a ∣ tau → ¬ IsUnit a → ¬ Associated a tau →
       Irreducible a ∧ ¬ Prime a ∧
       ∃! n, Galois.ok n ∧ CM.Weight Galois.c 1 n ∧ Associated a (S.μ n)) ∧
     Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ TwentyTwo

/-- The arithmetic data have to exist, including actions on *all* numerical
periods. Merely proving membership of the coordinates is insufficient. -/
def ComparisonInput : Prop :=
  ∃ (D I σ σ' : Type) (_ : Field D) (_ : Algebra k D),
    Nonempty (Actions D I) ∧
    (∃ Q : Coordinates zetaLog σ, Named Q.y) ∧
    Nonempty (Coordinates iterated σ')

theorem target_of_comparison : ComparisonInput → Target := by
  rintro ⟨D,I,σ,σ',hD,hk,⟨H⟩,⟨Q,hq⟩,⟨Q'⟩⟩
  obtain ⟨h,h',hrest⟩ := H.principal Q hq Q'
  exact ⟨σ,σ',H.F.system,Q.y,Q'.y,H.finite_dependence,H.complex_conj,h,h',
    fun _ _ hd => H.F.system.not_prime hd H.pairs,fun _ ha hu he => H.proper ha hu he,hrest⟩

/-- Two diagnostic consequences of the target itself. -/
theorem target_obstruction (h : Target) :
    (1 : ℂ) / (Real.pi : ℂ) ∉ P ∧ (Real.sqrt Real.pi : ℂ) ∉ P := by
  obtain ⟨_,_,S,_⟩ := h
  exact ⟨Criterion.reciprocal_pi_not_mem S, Criterion.sqrt_pi_not_mem S⟩

/-- An elementary numerical obstruction forced by primality. -/
theorem target_inverse_zeta (h : Target) : (riemannZeta 3)⁻¹ ∉ P := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := h
  intro hm
  have hd := (Criterion.dvd_iff_div_mem hp.ne_zero 1).mpr (by
    change (1:ℂ) / riemannZeta 3 ∈ P
    rwa [one_div])
  exact hp.not_dvd_one hd

end PeriodFactor.Numbers
