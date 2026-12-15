import EulerGap
import PeriodFactor.OrbitDensity
import PeriodFactor.Numbers

/-! # The Euler response over a dense set of algebraic points

Linear tests at the original complex tuple require descent to algebraic
coefficients. A common finite set of basis coordinates suffices for all
coefficients of a separating functional.
-/

noncomputable section
namespace NumericalBridge.DenseEuler
open PeriodFactor.Numbers PeriodFactor.FiniteMotion MvPolynomial EulerGap

variable {ι J I : Type*}

/-- The joint tuple records the two matrices in disjoint variables. -/
def pair {K : Type*} (q v : Matrix ι ι K) : (ι × ι) ⊕ (ι × ι) → K :=
  Sum.elim (fun e => q e.1 e.2) (fun e => v e.1 e.2)

/-- Every algebraic specialization of the joint tuple occurs among the samples. -/
def Covers (q v : Matrix ι ι ℂ) (u z : I → Matrix ι ι k) : Prop :=
  ∀ r s : Matrix ι ι k, Point (pair q v) (pair r s) → ∃ i, u i = r ∧ z i = s

variable [Fintype J]

theorem span_of_tests {F E : Type*} [Field F] [Field E] [Algebra F E]
    (a : J → E) (b : I → J → F)
    (h : ∀ c : J → F, (∀ i, ∑ j, b i j * c j = 0) →
      ∑ j, a j * algebraMap F E (c j) = 0) :
    a ∈ Submodule.span E (Set.range fun i j => algebraMap F E (b i j)) := by
  classical
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let c (j : J) := f (Pi.single j 1)
  have rep (v : J → E) : f v = ∑ j, v j * c j := by
    calc
      f v = f (∑ j, v j • (Pi.single j 1 : J → E)) := by
        simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, c]
  have hc (i : I) : ∑ j, b i j • c j = 0 := by
    simp only [Algebra.smul_def]
    rw [← rep (fun j => algebraMap F E (b i j))]
    exact hker (Submodule.subset_span (Set.mem_range_self i))
  let e := Module.Free.chooseBasis F E
  let s := Finset.univ.biUnion fun j => (e.repr (c j)).support
  have he (j : J) : c j = ∑ t ∈ s, algebraMap F E (e.coord t (c j)) * e t := by
    have hs : (e.repr (c j)).support ⊆ s :=
      fun t ht => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht⟩
    refine (e.linearCombination_repr (c j)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs
      (fun i a => a • e i) (fun i _ => zero_smul _ _)]
    simp only [Algebra.smul_def]
    rfl
  apply hf
  rw [rep]
  calc
    ∑ j, a j * c j =
        ∑ j, ∑ t ∈ s, a j * algebraMap F E (e.coord t (c j)) * e t := by
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [he j, Finset.mul_sum]
      simp only [mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← Finset.sum_mul, h (fun j => e.coord t (c j)) ?_, zero_mul]
      intro i
      have hi := congrArg (e.coord t) (hc i)
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using hi

variable [Fintype ι] [DecidableEq ι]

private def test (w : ι → ℕ) (x y : J → ι) (c : J → k) :
    MvPolynomial ((ι × ι) ⊕ (ι × ι)) k :=
  ∑ j, ((∑ t, X (Sum.inl (x j,t)) * C (w t : k) * X (Sum.inr (t,y j))) -
    C (Matrix.diagonal (fun i => (w i : k)) (x j) (y j))) * C (c j)

private theorem eval_test {K : Type*} [Field K] [Algebra k K]
    (w : ι → ℕ) (x y : J → ι) (c : J → k) (q v : Matrix ι ι K) :
    aeval (pair q v) (test w x y c) =
      ∑ j, response w q v (x j) (y j) * algebraMap k K (c j) := by
  simp only [test, map_sum, map_mul, map_sub, aeval_X, aeval_C, map_natCast,
    response, Matrix.sub_apply, euler, Matrix.mul_apply, pair, Sum.elim_inl, Sum.elim_inr]
  simp [Matrix.diagonal_apply, apply_ite]

set_option maxHeartbeats 1100000 in
theorem response_mem (w : ι → ℕ) (x y : J → ι)
    {q v : Matrix ι ι ℂ} {u z : I → Matrix ι ι k} (h : Covers q v u z) :
    (fun j => response w q v (x j) (y j)) ∈ Submodule.span ℂ
      (Set.range fun i j => ((response (K := k) w (u i) (z i) (x j) (y j) : k) : ℂ)) := by
  refine span_of_tests (F := k) (E := ℂ) _ (fun i j => response w (u i) (z i) (x j) (y j)) ?_
  intro c hc
  rw [← eval_test w x y c q v]
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  refine dense (1 : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k) (by simp) _ ?_
  intro a ha _
  let r : Matrix ι ι k := fun i j => a (.inl (i,j))
  let s : Matrix ι ι k := fun i j => a (.inr (i,j))
  have he : a = pair r s := by funext t; cases t <;> rfl
  rw [he] at ha ⊢
  obtain ⟨i,hr,hs⟩ := h r s ha
  rw [← hr, ← hs, eval_test]
  exact hc i

end NumericalBridge.DenseEuler
#check NumericalBridge.DenseEuler.response_mem
#print axioms NumericalBridge.DenseEuler.response_mem
