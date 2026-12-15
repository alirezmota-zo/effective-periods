import FrameGroup
import SpanInterpolate
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Effective Hodge eigenvalues and algebraic diagonalization

First select an eigenbasis from the spanning family of Deligne pieces.
After transporting it by conjugation and comparison, specialize the
intertwiner equations over the field of algebraic numbers. Keeping the
determinant nonzero retains the entirety of the eigenbasis.
-/

noncomputable section
namespace NumericalBridge
open MvPolynomial PeriodFactor.Numbers PeriodFactor.FiniteMotion
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {n : Type} [DecidableEq n] [Fintype n]

theorem descend_intertwiner (A D : Matrix n n k) (U : Matrix n n ℂ) (hu : IsUnit U)
    (he : A.map (algebraMap k ℂ) * U = U * D.map (algebraMap k ℂ)) :
    ∃ q : Matrix n n k, IsUnit q ∧ A = q * D * q⁻¹ := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  have hd : aeval (flat U) (detPoly n k) ≠ 0 := by
    rw [PeriodFactor.FiniteMotion.eval_det]
    exact (U.isUnit_iff_isUnit_det.mp hu).ne_zero
  obtain ⟨a,ha,da⟩ := exists_point _ hd
  rw [PeriodFactor.FiniteMotion.eval_det] at da
  let q := restore a
  have uq : IsUnit q := q.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr da)
  have eq : A * q = q * D := by
    refine Matrix.ext fun i j => ?_
    let p : MvPolynomial (n × n) k :=
      (∑ l, C (A i l) * X (l,j)) - (∑ l, X (i,l) * C (D l j))
    have ev {K : Type} [Field K] [Algebra k K] (V : Matrix n n K) :
        aeval (flat V) p = (A.map (algebraMap k K) * V) i j -
          (V * D.map (algebraMap k K)) i j := by
      simp only [p,map_sub,map_sum,map_mul,aeval_X,aeval_C,Matrix.mul_apply,Matrix.map_apply,flat]
    have hp : aeval (flat q) p = 0 := ha p (by rw [ev,he,sub_self])
    rw [ev,sub_eq_zero] at hp
    simpa using hp
  refine ⟨q,uq,?_⟩
  rw [← eq,q.mul_nonsing_inv_cancel_right A (q.isUnit_iff_isUnit_det.mp uq)]

open Module
/-- The first Hodge indices of the nonzero Deligne pieces yield the
nonnegative exponents in an eigenbasis. -/
theorem effective_eigenbasis (M : MHS n) (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1) :
    ∃ (w : n → ℕ) (V : Matrix n n ℂ), IsUnit V ∧
      (M.mu HodgeSpan.two).val * V = V * Matrix.diagonal (fun j => (2:ℂ)^w j) := by
  classical
  let I := Σ i : ℤ × ℤ, M.piece i
  let v : I → (n → ℂ) := fun i => i.2.val
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℂ v
  have span : ⊤ ≤ Submodule.span ℂ (Set.range (v ∘ a)) := by
    rw [hs,← M.iSup_piece]
    refine iSup_le fun i x hx => Submodule.subset_span ?_
    exact ⟨⟨i,x,hx⟩,rfl⟩
  let b := Basis.mk hi span
  letI : Finite κ := Module.Finite.finite_basis b
  letI : Fintype κ := Fintype.ofFinite _
  let e : κ ≃ n := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (finrank_pi ℂ))
  let B := b.reindex e
  let s := Pi.basisFun ℂ n
  let V := s.toMatrix B
  let w := fun j => (a (e.symm j)).1.1.toNat
  have hV : IsUnit V := IsUnit.of_mul_eq_one (B.toMatrix s) (s.toMatrix_mul_toMatrix_flip B)
  have hv (i j) : V i j = v (a (e.symm j)) i := by
    simp [V,s,B,b,Basis.toMatrix_apply]
  have hv' (j) : v (a (e.symm j)) ≠ 0 := hi.ne_zero _
  refine ⟨w,V,hV,Matrix.ext fun i j => ?_⟩
  let r := a (e.symm j)
  have hne : M.piece r.1 ≠ ⊥ := by
    intro hh
    have hmem : v r ∈ M.piece r.1 := r.2.property
    rw [hh,Submodule.mem_bot] at hmem
    exact hv' j hmem
  have hw : r.1.1 = (w j : ℤ) := (Int.toNat_of_nonneg (he r.1 hne)).symm
  have hm := HodgeSpan.weight M HodgeSpan.two r.1 (v r) r.2.property
  rw [hw,zpow_natCast] at hm
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  simp only [hv]
  have hmi := congrFun hm i
  rw [Pi.smul_apply,smul_eq_mul,mul_comm] at hmi
  exact hmi

namespace Frame.Mot
variable {F : Frame}

/-- The algebraic right matrix of a motion whose left representative is
conjugate to the effective Hodge doubling admits a dyadic eigenbasis over k. -/
theorem diagonalize (d : F.Mot) (M : MHS F.ι)
    (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1)
    (hc : ∃ y ∈ F.X.group, M.mu HodgeSpan.two = y * (rep F d).val * y⁻¹) :
    ∃ (q : Matrix F.ι F.ι k) (w : F.ι → ℕ), IsUnit q ∧
      d.val = q * Matrix.diagonal (fun i => (2:k)^w i) * q⁻¹ := by
  obtain ⟨w,V,uV,hV⟩ := effective_eigenbasis M he
  obtain ⟨y,_,hy⟩ := hc
  have hY : d.left.val.val * (y⁻¹).val = (y⁻¹).val * (M.mu HodgeSpan.two).val := by
    rw [hy,Units.val_mul,Units.val_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Units.inv_mul,Matrix.one_mul]
    rfl
  let D := Matrix.diagonal (fun i => (2:k)^w i)
  have hD : D.map (algebraMap k ℂ) = Matrix.diagonal (fun i => (2:ℂ)^w i) := by
    unfold D
    rw [Matrix.diagonal_map (map_zero _)]
    simp only [map_pow,map_ofNat]
  let U := F.B⁻¹ * ((y⁻¹).val * V)
  have hU : IsUnit U :=
    (Matrix.isUnit_nonsing_inv_iff.mpr F.orbit.unit).mul ((y⁻¹).isUnit.mul uV)
  have hB : F.B * U = (y⁻¹).val * V :=
    F.B.mul_nonsing_inv_cancel_left _ (F.B.isUnit_iff_isUnit_det.mp F.orbit.unit)
  have ht : d.val.map (algebraMap k ℂ) * U = U * D.map (algebraMap k ℂ) := by
    apply F.orbit.unit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,← d.acts,Matrix.mul_assoc,hB,← Matrix.mul_assoc,hY,
      Matrix.mul_assoc,hV,hD,← Matrix.mul_assoc F.B,hB,Matrix.mul_assoc]
  obtain ⟨q,uq,eq⟩ := descend_intertwiner d.val D U hU ht
  exact ⟨q,w,uq,eq⟩

end Frame.Mot

#print axioms descend_intertwiner
#print axioms effective_eigenbasis
#print axioms Frame.Mot.diagonalize
end NumericalBridge
