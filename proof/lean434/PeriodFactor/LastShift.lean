import PeriodFactor.TripleShift

/-!
# The second entry in the bottom row

Swap the two fixed rows in joint specialization to separate the second
entry in the last row. Invertibility and triangularity force the relative
matrix to have entries zero and one at the first two places of column m.
-/

namespace PeriodFactor.FiniteMotion
open MvPolynomial
section
variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq ι]
    {B : Matrix ι ι K} {i m j : ι} [Fintype ι]

private theorem ThreeRows.top_product (h : ThreeRows B i m j)
    (M : Matrix ι ι K) (a : ι) : (B * M) i a = B i i * M i a := by
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [h.1 l]
  simp [ite_mul]

private theorem ThreeRows.middle_product (h : ThreeRows B i m j) (him : i ≠ m)
    (M : Matrix ι ι K) (a : ι) : (B * M) m a = B m i * M i a + B m m * M m a := by
  have e (l) : B m l = (if l = i then B m i else 0) + (if l = m then B m m else 0) := by
    rw [h.2.1 l]
    by_cases hl : l = i
    · subst l; simp [him]
    simp [hl]
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [e l, add_mul]
  rw [Finset.sum_add_distrib]
  simp [ite_mul]

private theorem ThreeRows.bottom_product (h : ThreeRows B i m j)
    (him : i ≠ m) (hji : j ≠ i) (hjm : j ≠ m) (M : Matrix ι ι K) (a : ι) :
    (B * M) j a = B j i * M i a + B j m * M m a + M j a := by
  have e (l) : B j l = (if l = i then B j i else 0) +
      (if l = m then B j m else 0) + (if l = j then 1 else 0) := by
    rw [h.2.2 l]
    by_cases hi : l = i
    · subst l; simp [him, hji.symm]
    by_cases hm : l = m
    · subst l; simp [hi, hjm.symm]
    simp [hi, hm]
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [e l, add_mul, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [ite_mul]

theorem ThreeRows.motion_last {Q R : Matrix ι ι k} (h : ThreeRows B i m j)
    (hq : Point (flat B) (flat Q)) (hu : IsUnit Q)
    (him : i ≠ m) (hji : j ≠ i) (hjm : j ≠ m)
    (h1 : ∀ l, R i l = Q i l) (h2 : ∀ l, R m l = Q m l) :
    (B * (Q⁻¹ * R).map (algebraMap k K)) j m = B j m + algebraMap k K (R j m - Q j m) := by
  have q : ThreeRows Q i m j := h.point hq
  obtain ⟨qi,qm⟩ := q.pivots hu him
  let M := Q⁻¹ * R
  have e : Q * M = R := Q.mul_nonsing_inv_cancel_left R (Q.isUnit_iff_isUnit_det.mp hu)
  have ei : M i m = 0 := by
    apply mul_left_cancel₀ qi
    rw [← q.top_product, e, h1, q.1 m, if_neg him.symm, mul_zero]
  have em : M m m = 1 := by
    apply mul_left_cancel₀ qm
    have a := q.middle_product him M m
    rw [e, h2, ei, mul_zero, zero_add] at a
    rw [mul_one]
    exact a.symm
  have ej : M j m = R j m - Q j m := by
    have a := q.bottom_product him hji hjm M m
    rw [e, ei, em, mul_one, mul_zero, zero_add, add_comm] at a
    exact eq_sub_iff_add_eq.mpr a.symm
  change (B * M.map (algebraMap k K)) j m = _
  rw [h.bottom_product him hji hjm, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
    ei, em, ej, map_one, map_zero, mul_one, mul_zero, zero_add]
end

theorem last_shift {k K ι : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K}
    {i m j : ι} (hu : IsUnit B) (O : Ternary k B) (h : ThreeRows B i m j)
    (him : i ≠ m) (hji : j ≠ i) (hjm : j ≠ m)
    (σ : K ≃ₐ[k] K) (h1 : ∀ l, σ (B i l) = B i l) (h2 : ∀ l, σ (B m l) = B m l)
    (h3 : σ (B j m) ≠ B j m) :
    Shift k (flat B) (B j m) := by
  have he : ∀ p : MvPolynomial (ι × ι) k,
      aeval (flat B) p = 0 → aeval (flat (B.map σ)) p = 0 := by
    intro p hp
    have eq := congrArg σ.toAlgHom hp
    rw [comp_aeval_apply, map_zero] at eq
    exact eq
  obtain ⟨Q,R,hQ,hR,uQ,uR,hm,hi,hne⟩ :=
    joint_points k (i := m) (m := i) (j := j) he hu (hu.map σ.toRingHom.mapMatrix) h2 h1 h3
  have hu' : IsUnit (Q⁻¹ * R) := (Matrix.isUnit_nonsing_inv_iff.mpr uQ).mul uR
  obtain ⟨L,hL,e⟩ := right_matrix B (Q⁻¹ * R) hu'
  refine ⟨L,X (j,m),R j m - Q j m,hL,?_,aeval_X _ _,sub_ne_zero.mpr hne,?_⟩
  · intro q hq
    rw [e]
    exact O Q R hQ hR uQ uR q hq
  · rw [aeval_X,e]
    exact h.motion_last hQ uQ him hji hjm hi hm

end PeriodFactor.FiniteMotion
