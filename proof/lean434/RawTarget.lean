import RawProbes
import GradeScale
import RawNames
import DetectIff
import RecoverWeights
import PeriodFactor.DirectLaw

/-! # A criterion with no supplied coordinates, image equations, or named prime inputs -/
noncomputable section
namespace PeriodFactor.Numbers
open Moving Polynomial
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1400000

variable {I J : Type} {G : Grading k P} {T : I → P →ₐ[k] Polynomial P}
  {U : J → P →ₐ[k] Polynomial P} {big : Bool}

def Responds (G : Grading k P) (T : I → P →ₐ[k] Polynomial P) (s : ℕ) (a : P) : Prop :=
  ∃ i, G.part (s+1) (Grading.tangent (T i)) a ≠ 0

theorem RawProbes.responds_iff (R : RawProbes big G T) {s : ℕ} {a : P}
    (ha : (a:ℂ) ∈ Submodule.span k (raw big s)) :
    Responds G T s a ↔ (a:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw big) s := by
  constructor
  · rintro ⟨i,hi⟩ h
    exact hi (lower_killed G (T i) R.grade (R.tate i) (R.one i) R.degree s a h)
  · exact R.detect s a ha

structure ThreeResponses (G : Grading k P) (T : I → P →ₐ[k] Polynomial P) : Prop where
  log : Responds G T 0 logTwo
  single : Responds G T 2 zetaThree
  double : Responds G T 7 zeta35

theorem RawProbes.named (R : RawProbes false G T) (H : ThreeResponses G T) :
    ∃ σ : Type, ∃ Q : Coordinates zetaLog σ, Named Q.y := by
  obtain ⟨D,h⟩ := raw_named_picks
    ((R.responds_iff (Submodule.subset_span raw_logTwo)).mp H.log)
    ((R.responds_iff (Submodule.subset_span raw_zetaThree)).mp H.single)
    ((R.responds_iff (Submodule.subset_span raw_zeta35)).mp H.double)
  obtain ⟨Q,e⟩ := R.coordinates D
  exact ⟨D.Ix,Q,e.symm ▸ h⟩

theorem target_of_raw_probes (W : TateWeights) (R : RawProbes false G T)
    (S : RawProbes true G U) (H : ThreeResponses G T) : Target := by
  obtain ⟨_,Q,h⟩ := R.named H
  obtain ⟨Q',_⟩ := S.coordinates (chooseRaw true)
  exact target_of_system W.system rfl rfl W.units (G.scales R.grade) Q h Q'

/-- The weight system is necessary even if the target was proved in a different way. -/
theorem target_iff_weights_of_probes (R : RawProbes false G T)
    (S : RawProbes true G U) (H : ThreeResponses G T) : Target ↔ Nonempty TateWeights :=
  ⟨target_weights, fun ⟨W⟩ => target_of_raw_probes W R S H⟩

/-- The three prime conclusions use no CM data or divisor classification. -/
theorem primes_of_probes (R : RawProbes false G T) (H : ThreeResponses G T) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo := by
  obtain ⟨_,Q,h⟩ := R.named H
  have hp : ∀ a ∈ Set.range Q.y, Prime a := by
    rintro _ ⟨i,rfl⟩
    exact Q.T.prime_coord i
  exact ⟨hp _ h.1,hp _ h.2.1,hp _ h.2.2⟩

end PeriodFactor.Numbers
#check PeriodFactor.Numbers.target_of_raw_probes
#print axioms PeriodFactor.Numbers.primes_of_probes
#print axioms PeriodFactor.Numbers.target_iff_weights_of_probes
