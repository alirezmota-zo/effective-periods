import RawGenerators
import RawSeparation

/-! # Polynomial coordinates from tests on all the numerical generators

The quotient selection and both image equalities are unconditional.
The probes require additional arithmetic data on all effective periods.
-/
noncomputable section
namespace PeriodFactor.Numbers
open PeriodFactor.Moving
open Polynomial
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

abbrev RawChoice (big : Bool) := Selection {(tau:ℂ)} (raw big)

def chooseRaw (big : Bool) : RawChoice big := (Selection.exists _ _).some

theorem selected_image {big : Bool} (D : RawChoice big) :
    (P.val.comp (present k tau (D.picks (raw_le big)))).range = baseAlg big :=
  (D.picks_image _).trans (raw_eq big)

theorem selected_ranges :
    (P.val.comp (present k tau ((chooseRaw false).picks (raw_le false)))).range = zetaLog ∧
    (P.val.comp (present k tau ((chooseRaw true).picks (raw_le true)))).range = iterated :=
  ⟨selected_image _, selected_image _⟩

variable {I : Type} {big : Bool} {G : Grading k P} {T : I → P →ₐ[k] Polynomial P}

structure RawProbes (big : Bool) (G : Grading k P) (T : I → P →ₐ[k] Polynomial P) : Prop where
  grade : G.H tau = monomial 1 tau
  one : ∀ i a, (T i a).eval 1 = a
  tate : ∀ i, T i tau = monomial 1 tau
  finite : ∀ s a, FiniteDimensional k (LinearMap.range (G.response T s a))
  degree : ∀ n (a : P), (a:ℂ) ∈ raw big n → (G.H a).natDegree ≤ n+1
  stable : ∀ n (a : P), (a:ℂ) ∈ raw big n → ∀ s i,
    ((G.part (s+1) (Grading.tangent (T i)) a : P):ℂ) ∈ baseAlg big
  scalar : ∀ s (a : P), (a:ℂ) ∈ raw big s → ∀ i,
    ∃ u : k, G.part (s+1) (Grading.tangent (T i)) a = algebraMap k P u
  detect : ∀ s (a : P), (a:ℂ) ∈ Submodule.span k (raw big s) →
    (a:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw big) s →
    ∃ i, G.part (s+1) (Grading.tangent (T i)) a ≠ 0

namespace RawProbes
variable (R : RawProbes big G T) (D : RawChoice big)
include R in
theorem probes : Nonempty (G.Probes T (D.picks (raw_le big)) tau) := by
  let y := D.picks (raw_le big)
  let w : D.Ix → ℕ := fun i => i.1
  have mem (j : D.Ix) : (y j:ℂ) ∈ raw big (w j) := D.sub j.1 j.2.property
  have scal (s : ℕ) (j : Fiber w s) (i : I) :
      ∃ u : k, G.part (s+1) (Grading.tangent (T i)) (y j.val) = algebraMap k P u :=
    R.scalar s _ (by have m := mem j.val; rw [j.property] at m; exact m) i
  choose u hu using scal
  let f (s : ℕ) (j : Fiber w s) := Finsupp.linearCombination k (u s j)
  have ef (s : ℕ) (j : Fiber w s) (i : I) : f s j (Finsupp.single i 1) = u s j i := by
    dsimp only [f]
    rw [Finsupp.linearCombination_single,one_smul]
  refine ⟨⟨w,f,R.grade,R.one,R.tate,fun j => R.degree _ _ (mem j),R.finite,?_,?_,?_⟩⟩
  · intro s j i
    apply (D.picks_adjoin (raw_le big)).mpr
    rw [raw_eq]
    exact R.stable _ _ (mem j) s i
  · intro s j i
    rw [ef]
    exact hu s j i
  · intro s c hc
    obtain ⟨h,b⟩ := D.separation (raw_le big) s c hc
    let a : P := ∑ j ∈ c.support, c j • y j.val
    have e : (a:ℂ) = ∑ j ∈ c.support, c j • (y j.val:ℂ) := by
      change P.val (∑ j ∈ c.support, c j • y j.val) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => rfl)
    obtain ⟨i,hn⟩ := R.detect s a (by rw [e]; exact h) (by rw [e]; exact b)
    refine ⟨i,?_⟩
    simp only [ef]
    intro hz
    apply hn
    dsimp only [a]
    rw [map_sum]
    simp only [map_smul,hu,Algebra.algebraMap_eq_smul_one,smul_smul,← Finset.sum_smul,hz,zero_smul]

include R in
theorem coordinates : ∃ Q : Coordinates (baseAlg big) D.Ix, Q.y = D.picks (raw_le big) := by
  obtain ⟨p⟩ := R.probes D
  obtain ⟨m⟩ := p.pencil
  exact ⟨⟨D.picks (raw_le big),m.transport,fun c => m.fixed c,m.fixed_tau,selected_image D⟩,rfl⟩
end RawProbes
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.selected_ranges
#print axioms PeriodFactor.Numbers.RawProbes.coordinates
