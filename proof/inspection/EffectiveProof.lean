import EffectivePeriods
import ExactClosed

/-! Identification with the checked ring and application of the numerical theorem. -/
namespace PeriodQuestion
open MeasureTheory MvPolynomial PeriodFactor.Numbers

private theorem strict {n : ℕ} (p q : MvPolynomial (Fin n) ℚ) :
    Domain n {x | aeval x p < aeval x q} := by
  have h := Domain.pos (q - p)
  simpa only [map_sub, sub_pos] using h

theorem domain_iff {n : ℕ} {s : Set (Fin n → ℝ)} : Domain n s ↔ Semi n s := by
  constructor
  · intro h
    induction h with
    | pos p => simpa only [map_zero] using Semi.lt 0 p
    | inter _ _ hx hy => exact hx.inter hy
    | compl _ hx => exact hx.compl
  · intro h
    induction h with
    | lt p q => exact strict p q
    | le p q =>
      have h : {x : Fin n → ℝ | aeval x p ≤ aeval x q} =
          {x : Fin n → ℝ | aeval x q < aeval x p}ᶜ := by
        ext x
        change aeval x p ≤ aeval x q ↔ ¬ (aeval x q < aeval x p)
        rw [not_lt]
      rw [h]
      exact (strict q p).compl
    | inter _ _ hx hy => exact hx.inter hy
    | union _ _ hx hy => simpa only [Set.compl_inter, compl_compl] using
        (hx.compl.inter hy.compl).compl
    | compl _ hx => exact hx.compl

theorem same_ring : periods = P := by
  unfold periods P generators
  simp only [domain_iff]

theorem answer : result := by
  unfold result
  rw [same_ring]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hz, _, hl, _⟩ := NumericalBridge.numerical_target
  obtain ⟨D, b⟩ := NumericalBridge.paper.2.2.2.1
  exact ⟨NumericalBridge.answer73.1, fun a ha => ⟨D.deg a, (b a ha).1⟩,
    ⟨logTwo, rfl, hl, hl.irreducible⟩, ⟨zetaThree, rfl, hz, hz.irreducible⟩⟩

end PeriodQuestion
#print PeriodQuestion.periods
#print PeriodQuestion.result
#check PeriodQuestion.same_ring
#print axioms PeriodQuestion.same_ring
#check PeriodQuestion.answer
#print axioms PeriodQuestion.answer

/-! Transfer the closed numerical conclusions to the statement using only Mathlib. -/
namespace PeriodQuestion
open PeriodFactor.Numbers NumericalBridge

theorem value_eq (i : Names) :
    (Simultaneous.value i : ℂ) = prescribed i := by
  rcases i with p | (_ | n)
  · rfl
  · change ((doubleZeta 3 5 : ℝ) : ℂ) = prescribed (.inr none)
    unfold prescribed doubleZeta
    congr 1
    apply tsum_congr
    intro r
    apply tsum_congr
    intro s
    rcases r with _ | r
    · simp
    · simp only [Nat.succ_pos, true_and]
  · rfl

theorem principal : principalResults := by
  refine ⟨answer, ?_, ?_⟩
  · unfold presentation
    rw [same_ring]
    obtain ⟨⟨R, ht, E, hC, hX⟩, _, hi, hp, _⟩ := paper.2.1
    exact ⟨Simultaneous.value, value_eq, ⟨R, ⟨⟨tau, ht⟩, rfl⟩, E, hC, hX⟩,
      hi, hp, paper.2.2.2.2⟩
  · unfold scalarUnits
    rw [same_ring]
    obtain ⟨_, _, _, _, _, _, _, law, _⟩ := numerical_target
    exact ⟨law.units, (target_obstruction numerical_target).1⟩

end PeriodQuestion
#print PeriodQuestion.prescribed
#print PeriodQuestion.presentation
#print PeriodQuestion.scalarUnits
#print PeriodQuestion.principalResults
#check PeriodQuestion.value_eq
#print axioms PeriodQuestion.value_eq
#check PeriodQuestion.principal
#print axioms PeriodQuestion.principal

namespace PeriodQuestion
open PeriodFactor.Numbers NumericalBridge

theorem degree_result : degreeBound := by
  unfold degreeBound
  rw [same_ring]
  obtain ⟨D, h⟩ := paper.2.2.2.1
  exact ⟨D.deg, D.positive, D.mul, D.add, h⟩

theorem length_result : lengthExample := by
  unfold lengthExample
  rw [same_ring]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := numerical_target
  exact ⟨tau, zetaThree, rfl, rfl, h⟩

theorem euler_result : eulerExample := lemniscate_product

end PeriodQuestion
#print axioms PeriodQuestion.degree_result
#print axioms PeriodQuestion.length_result
#print axioms PeriodQuestion.euler_result

/-! Transfer the numerical laws to the separately stated Mathlib propositions. -/
namespace PeriodQuestion.Laws
open PeriodFactor.Numbers NumericalBridge
set_option maxHeartbeats 3200000

variable {S : PeriodFactor.CM.System tau Galois.Γ}

private theorem factors (hc : S.c = Galois.c) (ho : S.ok = Galois.ok)
    {a : P} {m : ℕ} {ps : List P} (F : PeriodFactor.FactorLaw S a m ps) :
    factorization tau S.μ a m ps := by
  refine ⟨F.source,F.retained,?_,F.exists_factors,fun l hi ha => ⟨F.length l hi ha,?_⟩⟩
  · have h := F.divisors
    rw [ho,hc] at h
    exact h
  · have h := F.shape l hi ha
    rw [ho,hc] at h
    exact h

private theorem classify (hc : S.c = Galois.c) (ho : S.ok = Galois.ok)
    {σ : Type} {y : σ → P} (L : NumericalLaw zetaLog S y) :
    classification tau S.μ := by
  refine ⟨S.zero,S.tate,?_,?_,?_⟩
  · intro n f i j hn hi hf hj
    have an : S.ok n := by rw [ho]; exact hn
    have af : S.ok f := by rw [ho]; exact hf
    have bn : PeriodFactor.CM.Weight S.c i n := by rw [hc]; exact hi
    have bf : PeriodFactor.CM.Weight S.c j f := by rw [hc]; exact hj
    exact ⟨S.mul an bn af bf,S.inj an bn af bf,S.mu_dvd_iff an bn af bf⟩
  · intro a m
    have h := L.tate_divisors m a
    rw [ho,hc] at h
    exact h
  · intro a m h
    obtain ⟨_,_,_,_,_,_,_,_,_,np,_⟩ := NumericalBridge.conclusions.1.1
    have hi := S.irr_type_iff h
    rw [ho,hc] at hi
    exact ⟨np a m h,hi⟩

theorem joint_laws : joint := by
  unfold joint
  rw [same_ring]
  obtain ⟨S,hc,ho,both⟩ := NumericalBridge.conclusions.2.1
  refine ⟨tau,S.μ,rfl,?_,?_⟩
  · obtain ⟨_,_,_,_,h,_⟩ := both false
    exact classify hc ho h
  · intro big
    obtain ⟨σ,y,e,he,L,E⟩ := both big
    refine ⟨σ,y,e,?_,L.inside,L.polynomial,E,L.extension.transfer,L.extension.survives,?_,?_⟩
    · intro i
      have h : y (e i) = Simultaneous.value i := congrFun he i
      rw [h]
      exact value_eq i
    · intro f hf
      obtain ⟨u,m,ps,hu,eq,hp,hm,F⟩ := L.extension.law f hf
      exact ⟨u,m,ps,hu,eq,hp,hm,factors hc ho F⟩
    · intro a ha h
      obtain ⟨m,ps,F⟩ := L.all_elements a ha h
      exact ⟨m,ps,factors hc ho F⟩

theorem numerical_results : principalResults ∧ joint := ⟨principal, joint_laws⟩

end PeriodQuestion.Laws

#print PeriodQuestion.Laws.classification
#print PeriodQuestion.Laws.factorization
#print PeriodQuestion.Laws.laws
#print PeriodQuestion.Laws.joint
#check PeriodQuestion.Laws.joint_laws
#print axioms PeriodQuestion.Laws.joint_laws
#check PeriodQuestion.Laws.numerical_results
#print axioms PeriodQuestion.Laws.numerical_results
theorem PeriodQuestion.full : PeriodQuestion.numericalResults :=
  ⟨PeriodQuestion.principal, PeriodQuestion.Laws.joint_laws,
    PeriodQuestion.degree_result, PeriodQuestion.length_result, PeriodQuestion.euler_result⟩

#print PeriodQuestion.numericalResults
#check PeriodQuestion.full
#print axioms PeriodQuestion.full
