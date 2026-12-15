import PeriodFactor.DirectLaw
import PeriodFactor.WeightedCover
import PeriodFactor.TateWeights
import PeriodFactor.SignElimination
import PeriodFactor.Shears
import PeriodFactor.Three

/-!
# Numerical reductions without global CM actions

The conclusions use the effective ring P and the original target. The
weighted cover, divisor labels, and mixed coordinates remain arithmetic
hypotheses. The equality of the two integral presentations is unconditional.
-/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion MvPolynomial
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

/-- A geometric hypothesis restricted to the two indicated rows. -/
def TwoRowInput (t y : P) : Prop :=
  Cover P t y ∧ AffineFree k (t : ℂ) (y : ℂ)

theorem log_two_of_rows (h : TwoRowInput tau logTwo) : Prime logTwo :=
  h.1.prime h.2

theorem zeta_three_of_rows (h : TwoRowInput (tau^3) zetaThree) : Prime zetaThree :=
  h.1.prime h.2

theorem twenty_two_of_rows (h : TwoRowInput (tau^3) zetaThree)
    (d : TateDegree tau) (hs : ∃ a b, tau = a*b ∧ Irreducible a ∧ Irreducible b) :
    TwentyTwo := twentyTwo_of_degree d hs (zeta_three_of_rows h)

/-- A single witness in every finite subproblem, independent of the
classification of Tate divisors or the full coordinate problem. -/
def ShearStages (F A : Type*) [Field F] [CommRing A] [Algebra F A] (v : Fin 3 → A) : Prop :=
  ∀ s : Finset A, ∃ (R : Subalgebra F A) (hy : ∀ i, v i ∈ R),
    (∀ a ∈ s, a ∈ R) ∧ Shears F (fun i => (⟨v i,hy i⟩ : R))

def ThreeShears : Prop := ShearStages k P three

theorem shear_stages {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    [IsAlgClosed F] [CharZero F] [IsDomain A] [CharZero A] {v : Fin 3 → A}
    (h : ShearStages F A v) : Stages F v := by
  intro s
  obtain ⟨R,hy,hs,hr⟩ := h s
  exact ⟨R,hy,hs,hr.stage⟩

theorem ThreeShears.stages (h : ThreeShears) : Stages k three := shear_stages h

theorem ThreeShears.primes (h : ThreeShears) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo :=
  ⟨h.stages.coordinate 0,h.stages.coordinate 1,h.stages.coordinate 2⟩

theorem ThreeShears.ideals (h : ThreeShears) (J : Ideal (MvPolynomial (Fin 3) k)) :
    (J.map (aeval three).toRingHom).comap (aeval three).toRingHom = J ∧
    (J.IsPrime → (J.map (aeval three).toRingHom).IsPrime) :=
  ⟨h.stages.sections.contract J,fun _ => h.stages.prime J⟩

theorem ThreeShears.twenty_two (h : ThreeShears) (F : TateWeights) :
    TwentyTwo :=
  twentyTwo_of_degree F.system.toDegree F.system.split_tate h.primes.1

def MixedCoordinates : Prop :=
  ∃ (σ ρ : Type), (∃ Q : Coordinates zetaLog σ, Named Q.y) ∧
    Nonempty (Coordinates iterated ρ)

/-- Three independently stated sufficient inputs. In particular the
scaling action need not agree from one finite tuple to the next. -/
theorem target_of_weights (F : TateWeights) (h : WeightedCover P tau)
    (q : MixedCoordinates) : Target := by
  obtain ⟨σ,ρ,⟨Q,hn⟩,⟨Q'⟩⟩ := q
  exact target_of_system F.system rfl rfl F.units h.scales Q hn Q'

/-- The same motion criterion can be stated in the real-algebraic
presentation without assuming any comparison of the two rings. -/
theorem target_from_kz (F : TateWeights)
    (h : ∃ t : KZ.periodRing, (t : ℂ) = (tau : ℂ) ∧ WeightedCover KZ.periodRing t)
    (q : MixedCoordinates) : Target := by
  rw [kz_eq] at h
  obtain ⟨t,he,ht⟩ := h
  have e : t = tau := Subtype.ext he
  exact target_of_weights F (e ▸ ht) q

end PeriodFactor.Numbers

