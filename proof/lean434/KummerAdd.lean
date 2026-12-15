import BettiTransfer

/-! # Addition of Kummer extensions
Pull back the direct sum along the diagonal of the weight-zero quotient.
Then add the two Tate coordinates to form the quotient.
-/
noncomputable section
namespace NumericalBridge
open Matrix
open OAI.NumberTheory.Transcendence
open Groups MixedTate
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

namespace KummerSum

private def pair (x y : ℂ) : TMatrix (Fin 3) :=
  TMatrix.ofMatrix ![1,1,0] !![tatePeriod,0,x; 0,tatePeriod,y; 0,0,1] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)

private lemma pair_deg (x y : ℂ) : (pair x y).deg = ![(1:ℤ),1,0] := rfl

private lemma pair_period (x y : ℂ) :
    (pair x y).P.val = !![tatePeriod,0,x; 0,tatePeriod,y; 0,0,1] := rfl

private def embed : Matrix (Fin 2 ⊕ Fin 2) (Fin 3) ℂ :=
  fromRows !![1,0,0; 0,0,1] !![0,1,0; 0,0,1]

private def project : Matrix (Fin 2) (Fin 3) ℂ :=
  !![1,1,0; 0,0,1]

private lemma embed_inj : Function.Injective embed.mulVec := by
  intro v w e
  have h := congrFun e (Sum.inl 0)
  have k := congrFun e (Sum.inr 0)
  have l := congrFun e (Sum.inl 1)
  simp [embed,mulVec,dotProduct,Fin.sum_univ_succ] at h k l
  funext i
  fin_cases i
  · exact h
  · exact k
  · exact l

private lemma project_surj : Function.Surjective project.mulVec := by
  intro v
  refine ⟨![v 0,0,v 1],?_⟩
  funext i
  fin_cases i <;> simp [project,mulVec,dotProduct,Fin.sum_univ_succ]

private lemma embed_hom (x y : ℂ) : (pair x y).toSys.IsHom
    ((TMatrix.step 0 x).toSys.sum (TMatrix.step 0 y).toSys) embed := by
  rw [← TMatrix.sum_toSys]
  apply TMatrix.isHom_of_period embed
  · apply isRationalPoint_matrix_iff.mpr
    rintro (i | i) j σ _
    all_goals
      change σ _ = _
      fin_cases i <;> fin_cases j <;> simp [embed]
  · rintro (i | i) j h
    all_goals
      fin_cases i <;> fin_cases j <;>
        simp_all [pair_deg,embed,TMatrix.step_deg,TMatrix.sum_deg]
  · ext i j
    rw [TMatrix.sum_P,glSum_val,TMatrix.step_P,TMatrix.step_P]
    cases i with
    | inl i | inr i =>
      fin_cases i <;> fin_cases j <;>
        simp [pair_period,embed,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ]

private lemma project_hom (x y : ℂ) : (pair x y).toSys.IsHom
    (TMatrix.step 0 (x+y)).toSys project := by
  apply TMatrix.isHom_of_period project
  · apply isRationalPoint_matrix_iff.mpr
    intro i j σ _
    change σ _ = _
    fin_cases i <;> fin_cases j <;> simp [project]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [pair_deg,project,TMatrix.step_deg]
  · ext i j
    rw [TMatrix.step_P]
    fin_cases i <;> fin_cases j <;>
      simp [pair_period,project,Matrix.mul_apply,Fin.sum_univ_succ]

end KummerSum

open KummerSum in
theorem kummer_add {p : RSys.Pred qbar HT} (cl : p.TensorClosed) {x y : ℂ}
    (hx : p (TMatrix.step 0 x).toSys) (hy : p (TMatrix.step 0 y).toSys) :
    p (TMatrix.step 0 (x+y)).toSys :=
  cl.subquotient (cl.sum hx hy)
    ⟨.of (Fin 3),(pair x y).toSys,embed,project,embed_hom x y,embed_inj,
      project_hom x y,project_surj⟩

end NumericalBridge

#print axioms NumericalBridge.kummer_add
