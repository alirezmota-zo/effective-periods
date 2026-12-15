import DescentMatrix
import ProjectorsTwist
import PeriodFactor.ConjugateClosure
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# A single algebraic basis adapted to all splittings of a filtration

Choose a homogeneous complex basis and specialize it with its inverse.
A matrix strictly raising the common filtration is strictly triangular
for every field conjugate of that basis and hence in the specialization.
-/
noncomputable section
namespace NumericalBridge.Projectors.Split
open PeriodFactor.Numbers PeriodFactor.FiniteMotion DenseEuler ReflectionPoint
open Module MvPolynomial TriangularDescent
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset ℕ}
  {A B : Split ι s} {D : Matrix ι ι ℂ}

def Strict (A : Split ι s) (D : Matrix ι ι ℂ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≤ j → A.P i * D * A.P j = 0

theorem Strict.transfer (h : Strict A D) (hab : A.Preserves B) (hba : B.Preserves A) :
    Strict B D := by
  intro i hi j hj hij
  calc
    B.P i * D * B.P j =
      B.P i * ((∑ r ∈ s, A.P r) * D * (∑ t ∈ s, A.P t)) * B.P j := by
        rw [A.complete,one_mul,mul_one]
    _ = 0 := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun r hr => ?_
      by_cases hir : i < r
      · rw [← mul_assoc, ← mul_assoc,hab i hi r hr hir,zero_mul,zero_mul,zero_mul]
      by_cases htj : t < j
      · rw [mul_assoc,mul_assoc,hba t ht j hj htj,mul_zero,mul_zero]
      rw [h r hr t ht (by omega),mul_zero,zero_mul]

def E (w : ι → ℕ) (l : ℕ) :=
  Matrix.diagonal (fun j => if w j = l then (1 : ℂ) else 0)

theorem homogeneous (A : Split ι s) :
    ∃ (w : ι → ℕ) (U : Matrix ι ι ℂ), (∀ j, w j ∈ s) ∧ IsUnit U ∧
      ∀ l ∈ s, A.P l * U = U * E w l := by
  classical
  let I := s × (ι → ℂ)
  let v : I → (ι → ℂ) := fun i => (A.P i.1.val).mulVec i.2
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℂ v
  have span : ⊤ ≤ Submodule.span ℂ (Set.range (v ∘ a)) := by
    rw [hs]
    intro x _
    have hx : x = ∑ j ∈ s, (A.P j).mulVec x := by
      rw [← Matrix.sum_mulVec,A.complete,Matrix.one_mulVec]
    rw [hx]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.subset_span (Set.mem_range.mpr ⟨(⟨i,hi⟩,x),rfl⟩)
  let b := Basis.mk hi span
  letI : Finite κ := Module.Finite.finite_basis b
  letI : Fintype κ := Fintype.ofFinite _
  let e : κ ≃ ι := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (finrank_pi ℂ))
  let B := b.reindex e
  let u := Pi.basisFun ℂ ι
  let U := u.toMatrix B
  let w := fun j => (a (e.symm j)).1.val
  have hU : IsUnit U := IsUnit.of_mul_eq_one (B.toMatrix u) (u.toMatrix_mul_toMatrix_flip B)
  have hv (i j) : U i j = v (a (e.symm j)) i := by
    simp [U,u,B,b,Basis.toMatrix_apply]
  have hw (j) : w j ∈ s := (a (e.symm j)).1.property
  refine ⟨w,U,hw,hU,fun l hl => Matrix.ext fun i j => ?_⟩
  have hm : (A.P l).mulVec (v (a (e.symm j))) =
      (if w j = l then (1:ℂ) else 0) • v (a (e.symm j)) := by
    change (A.P l).mulVec ((A.P (w j)).mulVec _) = _
    rw [Matrix.mulVec_mulVec,A.ortho l hl _ (hw j)]
    by_cases hj : l = w j
    · rw [if_pos hj,if_pos hj.symm,one_smul,hj]
    rw [if_neg hj,if_neg (Ne.symm hj),Matrix.zero_mulVec,zero_smul]
  rw [E,Matrix.mul_diagonal,Matrix.mul_apply,mul_comm (U i j)]
  simp only [hv]
  exact congrFun hm i

omit [DecidableEq ι] in
private theorem specialize_product {U V : Matrix ι ι ℂ} {R T : Matrix ι ι k}
    (hp : Point (pair U V) (pair R T)) (i j : ι)
    (h : ∀ σ : ℂ ≃ₐ[k] ℂ, (V.map σ * D * U.map σ) i j = 0) :
    (T.map (algebraMap k ℂ) * D * R.map (algebraMap k ℂ)) i j = 0 := by
  let p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ :=
    ∑ l, (∑ r, X (.inr (i,r)) * C (D r l)) * X (.inl (l,j))
  have ev {L : Type} (f : L → ℂ) (M N : Matrix ι ι L) :
      aeval (f ∘ pair M N) p = (N.map f * D * M.map f) i j := by
    simp [p,pair,Matrix.mul_apply]
  rw [← ev]
  refine conj_closure hp p fun σ => ?_
  rw [ev]
  exact h σ

private theorem homogeneous_coord {w : ι → ℕ} {U V : Matrix ι ι ℂ}
    (hw : ∀ i, w i ∈ s) (hU : ∀ l ∈ s, A.P l * U = U * E w l)
    (hV : ∀ l ∈ s, V * A.P l = E w l * V) (h : Strict A D)
    (i j : ι) (hij : w i ≤ w j) : (V * D * U) i j = 0 := by
  have h0 : E w (w i) * (V * D * U) * E w (w j) = 0 := by
    rw [← mul_assoc,← mul_assoc,← hV _ (hw i),mul_assoc _ U,← hU _ (hw j)]
    rw [mul_assoc V, mul_assoc V, ← mul_assoc _ (A.P (w j)), h _ (hw i) _ (hw j) hij,
      zero_mul,mul_zero]
  have he := congrArg (fun W : Matrix ι ι ℂ => W i j) h0
  simpa [E,Matrix.mul_diagonal,Matrix.diagonal_mul] using he

/-- The basis R and its inverse T are over k and work simultaneously for
every strict endomorphism of the filtered space. -/
theorem adapted (A : Split ι s) (h : ∀ τ : ℂ ≃ₐ[k] ℂ, A.Preserves (A.map τ)) :
    ∃ (w : ι → ℕ) (R T : Matrix ι ι k), R*T = 1 ∧ T*R = 1 ∧
      ∀ Y : Matrix ι ι ℂ, Strict A (Y-1) →
        Unitriangular w (T.map (algebraMap k ℂ) * Y * R.map (algebraMap k ℂ)) := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨w,U,hw,uU,hU⟩ := A.homogeneous
  have hu := U.isUnit_iff_isUnit_det.mp uU
  have hV : ∀ l ∈ s, U⁻¹ * A.P l = E w l * U⁻¹ := by
    intro l hl
    apply uU.mul_left_inj.mp
    rw [Matrix.mul_assoc,hU l hl,U.nonsing_inv_mul_cancel_left _ hu,
      U.nonsing_inv_mul_cancel_right _ hu]
  obtain ⟨a,ha,_⟩ := exists_point (b := pair U U⁻¹)
    (1 : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k) (by simp)
  let R : Matrix ι ι k := fun i j => a (.inl (i,j))
  let T : Matrix ι ι k := fun i j => a (.inr (i,j))
  have e : pair R T = a := by funext x; cases x <;> rfl
  rw [← e] at ha
  have rt := inverse_equation (U.mul_nonsing_inv hu) ha
  have tr : T * R = 1 := mul_eq_one_comm.mp rt
  refine ⟨w,R,T,rt,tr,fun Y hY i j hij => ?_⟩
  have hy : (T.map (algebraMap k ℂ) * (Y-1) * R.map (algebraMap k ℂ)) i j = 0 := by
    apply specialize_product ha
    intro σ
    have hE (l) : (E w l).map σ = E w l := by
      refine Matrix.ext fun x y => ?_
      rw [Matrix.map_apply,E,Matrix.diagonal_apply]
      split_ifs <;> simp
    apply homogeneous_coord (A := A.map σ) hw _ _
      (hY.transfer (h σ) (A.reverse σ h)) i j hij
    · intro l hl
      change (A.P l).map σ * U.map σ = _
      rw [← Matrix.map_mul,hU l hl,Matrix.map_mul,hE]
    · intro l hl
      change (U⁻¹).map σ * (A.P l).map σ = _
      rw [← Matrix.map_mul,hV l hl,Matrix.map_mul,hE]
  rw [mul_sub,mul_one,sub_mul,← Matrix.map_mul,tr,
    Matrix.map_one _ (map_zero _) (map_one _),Matrix.sub_apply,sub_eq_zero] at hy
  exact hy

#print axioms adapted

end NumericalBridge.Projectors.Split
