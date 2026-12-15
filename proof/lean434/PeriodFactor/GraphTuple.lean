import PeriodFactor.MatrixOrbit

/-!
# Adding polynomial observations to a comparison tuple

The second diagonal block is prescribed by polynomial functions of the
first block. Every point of the enlarged locus has this same form.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial

variable {k K ι κ : Type*} [Field k] [Field K] [Algebra k K]

def obs (r : κ × κ → MvPolynomial (ι × ι) k) (B : Matrix ι ι K) : Matrix κ κ K :=
  Matrix.of fun i j => aeval (flat B) (r (i,j))

def graphMat (r : κ × κ → MvPolynomial (ι × ι) k) (B : Matrix ι ι K) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) K :=
  Matrix.fromBlocks B 0 0 (obs r B)


private def graphVars (r : κ × κ → MvPolynomial (ι × ι) k) :
    (ι ⊕ κ) × (ι ⊕ κ) → MvPolynomial (ι × ι) k :=
  flat (Matrix.fromBlocks (restore X) 0 0 (restore r))

private theorem graphVars_eval (r : κ × κ → MvPolynomial (ι × ι) k) (B : Matrix ι ι K)
    (u : (ι ⊕ κ) × (ι ⊕ κ)) :
    aeval (flat B) (graphVars r u) = flat (graphMat r B) u := by
  rcases u with ⟨a|a,b|b⟩
  · exact aeval_X _ _
  · exact map_zero (aeval (R := k) (flat B))
  · exact map_zero (aeval (R := k) (flat B))
  · rfl

private theorem graph_eval (r : κ × κ → MvPolynomial (ι × ι) k) (B : Matrix ι ι K)
    (p : MvPolynomial ((ι ⊕ κ) × (ι ⊕ κ)) k) :
    aeval (flat B) (aeval (graphVars r) p) = aeval (flat (graphMat r B)) p := by
  rw [comp_aeval_apply,show (fun u => aeval (flat B) (graphVars r u)) =
      flat (graphMat r B) from funext (graphVars_eval r B)]

theorem graph_generic {B C : Matrix ι ι K} (r : κ × κ → MvPolynomial (ι × ι) k)
    (h : ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 → aeval (flat C) p = 0) :
    ∀ p : MvPolynomial ((ι ⊕ κ) × (ι ⊕ κ)) k, aeval (flat (graphMat r B)) p = 0 →
      aeval (flat (graphMat r C)) p = 0 := by
  intro p hp
  rw [← graph_eval] at hp ⊢
  exact h _ hp

private theorem graph_map (r : κ × κ → MvPolynomial (ι × ι) k) (A : Matrix ι ι k) :
    (graphMat r A).map (algebraMap k K) = graphMat r (A.map (algebraMap k K)) := by
  ext (i|i) (j|j)
  · rfl
  · exact map_zero (algebraMap k K)
  · exact map_zero (algebraMap k K)
  · exact (aeval_algebraMap_apply K (flat A) (r (i,j))).symm

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem graph_lift {B : Matrix ι ι K} {r : κ × κ → MvPolynomial (ι × ι) k}
    {Q : Matrix (ι ⊕ κ) (ι ⊕ κ) k}
    (hq : Point (flat (graphMat r B)) (flat Q)) (hu : IsUnit Q) :
    ∃ A : Matrix ι ι k, Point (flat B) (flat A) ∧ IsUnit A ∧
      Q.map (algebraMap k K) = graphMat r (A.map (algebraMap k K)) := by
  let A := Q.submatrix Sum.inl Sum.inl
  let e : ι × ι → (ι ⊕ κ) × (ι ⊕ κ) := fun u => (Sum.inl u.1,Sum.inl u.2)
  have hA : Point (flat B) (flat A) := by
    intro p hp
    have he := hq (rename e p) (by rw [aeval_rename]; exact hp)
    rw [aeval_rename] at he
    exact he
  have he : Q = graphMat r A := by
    ext i j
    have rel := hq (X (i,j) - rename e (graphVars r (i,j))) (by
      rw [map_sub,aeval_X,aeval_rename,sub_eq_zero]
      exact (graphVars_eval r B (i,j)).symm)
    rw [map_sub,aeval_X,aeval_rename,sub_eq_zero] at rel
    exact rel.trans (graphVars_eval r A (i,j))
  refine ⟨A,hA,?_,by rw [he,graph_map]⟩
  rw [he,graphMat,Matrix.isUnit_iff_isUnit_det,Matrix.det_fromBlocks_zero₂₁] at hu
  exact A.isUnit_iff_isUnit_det.mpr (isUnit_of_mul_isUnit_left hu)

end PeriodFactor.FiniteMotion
