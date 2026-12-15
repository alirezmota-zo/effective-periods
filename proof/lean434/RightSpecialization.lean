import ReflectionPoint

/-!
# Algebraic points over prescribed entries of a right motion

Specialize a complex motion and its inverse together over the algebraic
number field k. Every entry already in k is fixed by this specialization.
In particular the resulting motion extends every prescribed source column,
including its required zeros outside the source block.
-/
noncomputable section
namespace NumericalBridge.ReflectionPoint
open MvPolynomial PeriodFactor.Numbers PeriodFactor.FiniteMotion DenseEuler
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
variable {ι J : Type*} [Fintype ι] [DecidableEq ι]
  {B U : Matrix ι ι ℂ} {G : Subgroup (Matrix ι ι ℂ)ˣ}

theorem right_isUnit (O : MatrixOrbit k B G) (h : Right B G U) : IsUnit U := by
  obtain ⟨g, _, eg⟩ := h
  apply isUnit_of_mul_isUnit_right (x := B)
  rw [← eg]
  exact g.isUnit.mul O.unit

/-- Any nonempty principal open defined on the motion and its inverse
contains a right motion over k satisfying every joint polynomial relation. -/
theorem open_right (O : MatrixOrbit k B G) (h : Right B G U)
    (D : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k) (hd : aeval (pair U U⁻¹) D ≠ 0) :
    ∃ Q : Matrix ι ι k, IsUnit Q ∧ Right B G (Q.map (algebraMap k ℂ)) ∧
      Point (pair U U⁻¹) (pair Q Q⁻¹) ∧ aeval (pair Q Q⁻¹) D ≠ 0 := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨a,ha,da⟩ := exists_point D hd
  let Q : Matrix ι ι k := fun i j => a (.inl (i,j))
  let V : Matrix ι ι k := fun i j => a (.inr (i,j))
  have e : pair Q V = a := by
    funext x
    cases x <;> rfl
  rw [← e] at ha da
  have uv := inverse_equation
    (U.mul_nonsing_inv (U.isUnit_iff_isUnit_det.mp (right_isUnit O h))) ha
  have uq : IsUnit Q := IsUnit.of_mul_eq_one V uv
  have ev : Q⁻¹ = V := left_inv_eq_right_inv
    (Q.nonsing_inv_mul (Q.isUnit_iff_isUnit_det.mp uq)) uv
  refine ⟨Q,uq,specialize O h uq ha,?_⟩
  rw [ev]
  exact ⟨ha, da⟩

/-- One specialization fixes *all* entries of U that are algebraic. -/
theorem algebraic_right (O : MatrixOrbit k B G) (_u : IsUnit U) (h : Right B G U) :
    ∃ Q : Matrix ι ι k, IsUnit Q ∧ Right B G (Q.map (algebraMap k ℂ)) ∧
      ∀ i j (x : k), U i j = algebraMap k ℂ x → Q i j = x := by
  obtain ⟨Q,uq,hq,ha,_⟩ := open_right O h 1 (by simp)
  refine ⟨Q,uq,hq,?_⟩
  intro i j x hx
  have he := ha (X (Sum.inl (i,j)) - C x) (by
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero]
    exact hx)
  simpa [pair,sub_eq_zero] using he

theorem prescribed_right (O : MatrixOrbit k B G) (u : IsUnit U) (h : Right B G U)
    (R : ι → ι → Option k)
    (hr : ∀ i j x, R i j = some x → U i j = algebraMap k ℂ x) :
    ∃ Q : Matrix ι ι k, IsUnit Q ∧ Right B G (Q.map (algebraMap k ℂ)) ∧
      ∀ i j x, R i j = some x → Q i j = x := by
  obtain ⟨Q,uq,hq,ha⟩ := algebraic_right O u h
  exact ⟨Q,uq,hq,fun i j x hx => ha i j x (hr i j x hx)⟩

theorem subblock_right (O : MatrixOrbit k B G) (u : IsUnit U) (h : Right B G U)
    (e : J ↪ ι) (r : Matrix J J k)
    (he : ∀ i j, U (e i) (e j) = algebraMap k ℂ (r i j))
    (hz : ∀ i ∉ Set.range e, ∀ j, U i (e j) = 0) :
    ∃ Q : Matrix ι ι k, IsUnit Q ∧ Right B G (Q.map (algebraMap k ℂ)) ∧
      (∀ i j, Q (e i) (e j) = r i j) ∧ (∀ i ∉ Set.range e, ∀ j, Q i (e j) = 0) := by
  obtain ⟨Q,uq,hq,ha⟩ := algebraic_right O u h
  refine ⟨Q,uq,hq,fun i j => ha _ _ _ (he i j),?_⟩
  intro i hi j
  exact ha i (e j) 0 (by rw [hz i hi j,map_zero])

#print axioms open_right
#print axioms algebraic_right
#print axioms prescribed_right
#print axioms subblock_right

end NumericalBridge.ReflectionPoint
