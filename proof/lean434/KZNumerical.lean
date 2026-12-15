import KZCanonical
import RawGenerators
import MixedOrbit

/-! # The explicit numerical matrix and its degree-eight quotient -/
noncomputable section
namespace NumericalBridge.Depth.Ordinary
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Groups Curves MixedTate EDS Hoffman KZBridge
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

theorem seed : Seed numerical :=
  ⟨numerical_shuffle,numerical_letter,numerical_realizes⟩

def numericalData : SeriesData (Words ℂ Bool) := data seed

theorem all_cuts : Cuts numericalData.coeff numericalData.project := numericalData.cuts

theorem all_columns (w : List Bool) : numericalData.project w ∈ plane :=
  numericalData.projected w

def adapted (n : ℕ) : TMatrix (Curves.Word Bool n) := matrix seed n

theorem adapted_eq {A : Words ℂ Bool} (h : IsKZ A) (n : ℕ) :
    matrix (seed_of_kz h) n = adapted n := by
  obtain rfl := equals_numerical h
  rfl

theorem adapted_entry {n} (i j : Curves.Word Bool n) :
    (adapted n).P.val i j = tatePeriod ^ j.val.length * column numerical j i := rfl

theorem adapted_triangle {p : RSys.Pred qbar HT}
    (hg : p (adapted 8).toSys) (F : FrameFamily p) :
    p triangle.toSys := triangle_geometric seed hg F

lemma code_index (u) : code (index u) = spell u := by
  induction u <;> simp [code_append, code_singleton, *]

theorem ordinary_index (i : EDS.Index) :
    ordinary (EDS.Z ℚ i) = (-1)^(index i.val).length * (Hoffman.mzv (index i.val) : ℂ) := by
  have e : ordinary (EDS.Z ℚ i) = V 1 (spell i.val) := H.lift_word _ _
  rw [e, ← code_index,V,((admissible_index _).2 i.property).G_eq]
  push_cast
  rfl

theorem raw_admissible {s : List ℕ} (hs : Hoffman.Admissible s) (hne : s ≠ [])
    (big : Bool) : (Hoffman.mzv s : ℂ) ∈ raw big (s.sum-1) := by
  rw [exact_mzv, PeriodFactor.Harmonic.strictZ_mzv]
  cases s with
  | nil => contradiction
  | cons a l =>
    refine Or.inr (Or.inl ⟨l.length,(a::l).get,fun i => hs.1 _ (List.get_mem (a::l) i),?_,?_,rfl⟩)
    · have h := hs.2 _ (List.getLast?_eq_some_getLast hne)
      rw [List.getLast_eq_getElem] at h
      exact h
    · rw [← List.sum_ofFn, List.ofFn_get]
      have hp : 0 < a := hs.1 a (by simp)
      simp only [List.sum_cons]
      omega

theorem numerical_mem (w : List Bool) (S : Subalgebra k ℂ)
    (h : ∀ s, Hoffman.Admissible s → s.sum = w.length → (Hoffman.mzv s : ℂ) ∈ S) :
    numerical w ∈ S := by
  rw [numerical_apply]
  change ordinary (regAll ℚ (word ℚ w)) ∈ S
  refine grade_Z_le w.length
    ((S.toSubmodule.restrictScalars ℚ).comap ordinary.toLinearMap) ?_
    (show (regAll ℚ (word ℚ w)).val ∈ grade ℚ w.length from regAll_grade ℚ w)
  intro i hi
  change ordinary (EDS.Z ℚ i) ∈ S
  rw [ordinary_index]
  exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
    (h _ ((admissible_index _).2 i.property) ((sum_index i.val).trans hi))

theorem numerical_lower (w : List Bool) (big : Bool) (s : ℕ) (hw : w.length ≤ s) :
    numerical w ∈ lowerWeights {(tau:ℂ)} (raw big) s := by
  apply numerical_mem
  intro l hl he
  by_cases h : l = []
  · rw [h,mzv_nil,Complex.ofReal_one]; exact one_mem _
  have hpos : 0 < l.sum := by
    cases l with
    | nil => contradiction
    | cons a l =>
      have hh : 0 < a := hl.1 a (by simp)
      simp only [List.sum_cons]; omega
  apply Algebra.subset_adjoin
  exact Or.inr (Set.mem_iUnion.mpr ⟨l.sum-1,Set.mem_iUnion.mpr
    ⟨by omega,raw_admissible hl h big⟩⟩)

theorem numerical_base (w : List Bool) (big : Bool) : numerical w ∈ baseAlg big := by
  apply numerical_mem
  intro l hl _
  by_cases h : l = []
  · rw [h,mzv_nil,Complex.ofReal_one]; exact one_mem _
  exact raw_base big _ (raw_admissible hl h big)

end NumericalBridge.Depth.Ordinary
#print axioms NumericalBridge.Depth.Ordinary.all_cuts
#print axioms NumericalBridge.Depth.Ordinary.all_columns
#print axioms NumericalBridge.Depth.Ordinary.adapted_triangle
#print axioms NumericalBridge.Depth.Ordinary.numerical_lower
#print axioms NumericalBridge.Depth.Ordinary.numerical_base
