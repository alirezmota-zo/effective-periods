import EulerGap
import RawGenerators
import PeriodFactor.GradedTest

/-! # Finite matrix witnesses for detecting numerical generators

The vector of responses must lie in the complex span of the vectors
obtained by applying the top weight-lowering components to the entire
family at once. This permits a different finite matrix at each test.
-/
noncomputable section
namespace PeriodFactor.Numbers
open PeriodFactor.Moving
open NumericalBridge.EulerGap

variable {I : Type} {big : Bool} {G : Grading k P} {T : I → P →ₐ[k] Polynomial P}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

def topVector (G : Grading k P) (T : I → P →ₐ[k] Polynomial P)
    (s : ℕ) {J : Type} (x : J → P) (i : I) (u : J) : ℂ :=
  (G.part (s+1) (Grading.tangent (T i)) (x u) : P)

/-- One normalized matrix for each finite set of raw entries of the same
weight. A is the change of rows and V is a left inverse to A N. -/
def MatrixDetection (big : Bool) (G : Grading k P) (T : I → P →ₐ[k] Polynomial P) : Prop :=
  ∀ (s : ℕ) (J : Type) [Fintype J] (x : J → P), (∀ u, (x u:ℂ) ∈ raw big s) →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (A N V : Matrix ι ι ℂ) (w : ι → ℕ) (i j : J → ι),
      Shape w A ∧ Shape w N ∧
      (∀ a b, A a b ∈ lowerWeights {(tau:ℂ)} (raw big) s) ∧
      Below (lowerWeights {(tau:ℂ)} (raw big) s) w (s+1) N ∧
      V * (A*N) = 1 ∧
      (∀ u, w (j u) = w (i u) + (s+1)) ∧
      (∀ u, N (i u) (j u) = (x u:ℂ)) ∧
      (fun u => response w (A*N) V (i u) (j u)) ∈
        Submodule.span ℂ (Set.range (topVector G T s x))

private theorem span_vanish {J : Type} [Fintype J] (c : J → k) {v : I → J → ℂ}
    (h : ∀ i, (∑ u, c u • v i u) = 0)
    {y : J → ℂ} (hy : y ∈ Submodule.span ℂ (Set.range v)) :
    (∑ u, c u • y u) = 0 := by
  refine Submodule.span_induction (p := fun z _ => (∑ u, c u • z u) = 0)
    ?_ ?_ ?_ ?_ hy
  · rintro z ⟨i,rfl⟩
    exact h i
  · simp
  · intro a b _ _ ha hb
    simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib,ha,hb,add_zero]
  · intro r z _ hz
    simp only [Pi.smul_apply,smul_comm (c _) r,← Finset.smul_sum,hz,smul_zero]

theorem MatrixDetection.detect (H : MatrixDetection big G T) :
    ∀ s (a : P), (a:ℂ) ∈ Submodule.span k (raw big s) →
      (a:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw big) s →
      ∃ i, G.part (s+1) (Grading.tangent (T i)) a ≠ 0 := by
  classical
  intro s a ha outside
  obtain ⟨f,t,ht,_,e⟩ := Submodule.mem_span_iff_exists_finset_subset.mp ha
  let x : t → P := fun u => ⟨u.val,raw_le big s (ht u.property)⟩
  let c : t → k := fun u => f u
  have ex : ∑ u : t, c u • (x u:ℂ) = (a:ℂ) :=
    (Finset.sum_attach t (fun z => f z • z)).trans e
  have eq : ∑ u : t, c u • x u = a := by
    apply Subtype.ext
    change P.val (∑ u : t, c u • x u) = (a:ℂ)
    rw [map_sum]
    exact ex
  obtain ⟨ι,fi,di,A,N,V,w,i,j,b,d,m,small,hv,gap,entries,span⟩ :=
    H s t x (fun u => ht u.property)
  have nonzero := separates _ b d m small hv (Nat.succ_pos s) Finset.univ i j c
    (fun u _ => gap u) (by simp only [entries,ex]; exact outside)
  by_contra! h
  apply nonzero
  refine span_vanish c ?_ span
  intro l
  let L := G.part (s+1) (Grading.tangent (T l))
  have z : L (∑ u, c u • x u) = 0 := eq ▸ h l
  rw [map_sum] at z
  simp only [map_smul] at z
  have e' := congrArg P.val z
  rw [map_sum,map_zero] at e'
  exact e'

end PeriodFactor.Numbers

#check PeriodFactor.Numbers.MatrixDetection.detect
#print axioms PeriodFactor.Numbers.MatrixDetection.detect
