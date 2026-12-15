import PeriodFactor.Ternary

/-!
# A translation from three triangular rows

Agreement of the first two rows makes the corresponding entries of the
relative transformation equal to one and zero. The third row then reads
the difference of the two specializations.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial

def ThreeRows {ι K : Type*} [DecidableEq ι] [Zero K] [One K]
    (B : Matrix ι ι K) (i m j : ι) : Prop :=
  (∀ l, B i l = if l = i then B i i else 0) ∧
  (∀ l, B m l = if l = i then B m i else if l = m then B m m else 0) ∧
  (∀ l, B j l = if l = i then B j i else if l = m then B j m else if l = j then 1 else 0)

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq ι]
    {B : Matrix ι ι K} {i m j : ι}

theorem ThreeRows.point (h : ThreeRows B i m j)
    {q : ι × ι → k} (hq : Point (flat B) q) : ThreeRows (restore q) i m j := by
  have zero (a l) (e : B a l = 0) : restore q a l = 0 := by
    have hz := hq (X (a,l)) (by rw [aeval_X]; exact e)
    rwa [aeval_X] at hz
  refine ⟨?_, ?_, ?_⟩
  · intro l
    by_cases hl : l = i
    · subst l; rw [if_pos rfl]
    rw [if_neg hl]
    exact zero _ _ ((h.1 l).trans (if_neg hl))
  · intro l
    by_cases hi : l = i
    · subst l; rw [if_pos rfl]
    rw [if_neg hi]
    by_cases hm : l = m
    · subst l; rw [if_pos rfl]
    rw [if_neg hm]
    exact zero _ _ (by rw [h.2.1, if_neg hi, if_neg hm])
  · intro l
    by_cases hi : l = i
    · subst l; rw [if_pos rfl]
    rw [if_neg hi]
    by_cases hm : l = m
    · subst l; rw [if_pos rfl]
    rw [if_neg hm]
    by_cases hj : l = j
    · rw [if_pos hj]
      have e := hq (X (j,l) - 1) (by
        rw [map_sub, aeval_X, map_one, sub_eq_zero]
        exact (h.2.2 l).trans ((if_neg hi).trans ((if_neg hm).trans (if_pos hj))))
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at e
    rw [if_neg hj]
    exact zero _ _ (by rw [h.2.2, if_neg hi, if_neg hm, if_neg hj])

variable [Fintype ι]

private theorem ThreeRows.first_mul (h : ThreeRows B i m j)
    (M : Matrix ι ι K) (a : ι) : (B * M) i a = B i i * M i a := by
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [h.1 l]
  simp [ite_mul]

private theorem ThreeRows.middle_mul (h : ThreeRows B i m j) (him : i ≠ m)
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

private theorem ThreeRows.last_mul (h : ThreeRows B i m j)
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

/-- Invertibility alone forces the two leading pivots to be nonzero. -/
theorem ThreeRows.pivots (h : ThreeRows B i m j) (hu : IsUnit B) (him : i ≠ m) :
    B i i ≠ 0 ∧ B m m ≠ 0 := by
  have e := Matrix.mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hu)
  have ei : B i i * B⁻¹ i i = 1 := by
    rw [← h.first_mul, e, Matrix.one_apply_eq]
  have hi := left_ne_zero_of_mul (ei.trans_ne one_ne_zero)
  have eim : B i i * B⁻¹ i m = 0 := by
    rw [← h.first_mul, e, Matrix.one_apply_ne him]
  have hz := (mul_eq_zero.mp eim).resolve_left hi
  have em : B m m * B⁻¹ m m = 1 := by
    have a := h.middle_mul him B⁻¹ m
    rw [e, Matrix.one_apply_eq, hz, mul_zero, zero_add] at a
    exact a.symm
  exact ⟨hi, left_ne_zero_of_mul (em.trans_ne one_ne_zero)⟩

theorem ThreeRows.motion_of_unit {Q R : Matrix ι ι k} (h : ThreeRows B i m j)
    (hq : Point (flat B) (flat Q)) (hu : IsUnit Q)
    (him : i ≠ m) (hji : j ≠ i) (hjm : j ≠ m)
    (h1 : ∀ l, R i l = Q i l) (h2 : ∀ l, R m l = Q m l) :
    (B * (Q⁻¹ * R).map (algebraMap k K)) j i = B j i + algebraMap k K (R j i - Q j i) := by
  have q : ThreeRows Q i m j := h.point hq
  obtain ⟨qi,qm⟩ := q.pivots hu him
  let M := Q⁻¹ * R
  have e : Q * M = R := Q.mul_nonsing_inv_cancel_left R (Q.isUnit_iff_isUnit_det.mp hu)
  have ei : M i i = 1 := by
    apply mul_left_cancel₀ qi
    rw [← q.first_mul, e, h1, mul_one]
  have em : M m i = 0 := by
    apply mul_left_cancel₀ qm
    have a := q.middle_mul him M i
    rw [e, h2, ei, mul_one] at a
    exact add_left_cancel ((a.symm.trans (add_zero _).symm).trans (by rw [mul_zero]))
  have ej : M j i = R j i - Q j i := by
    have a := q.last_mul him hji hjm M i
    rw [e, ei, em, mul_one, mul_zero, add_zero, add_comm] at a
    exact eq_sub_iff_add_eq.mpr a.symm
  change (B * M.map (algebraMap k K)) j i = _
  rw [h.last_mul him hji hjm, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
    ei, em, ej, map_one, map_zero, mul_one, mul_zero, add_zero]

-- Preserve the version with explicit pivot assumptions for callers that
-- already have them. The stronger theorem above only needs a unit at Q.
set_option linter.unusedVariables false in
theorem ThreeRows.motion {Q R : Matrix ι ι k} (h : ThreeRows B i m j)
    (hq : Point (flat B) (flat Q)) (hu : IsUnit Q)
    (him : i ≠ m) (hji : j ≠ i) (hjm : j ≠ m)
    (ht : B i i ≠ 0) (hm : B m m ≠ 0)
    (h1 : ∀ l, R i l = Q i l) (h2 : ∀ l, R m l = Q m l) :
    (B * (Q⁻¹ * R).map (algebraMap k K)) j i = B j i + algebraMap k K (R j i - Q j i) :=
  h.motion_of_unit hq hu him hji hjm h1 h2

end PeriodFactor.FiniteMotion
