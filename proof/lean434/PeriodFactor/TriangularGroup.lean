import PeriodFactor.ConcreteEight

/-! # The weighted lower triangular group of the numerical three-row block -/
noncomputable section
namespace PeriodFactor.Numbers
open Matrix ComplexConjugate
set_option maxHeartbeats 800000

def Triangle (B : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  B 0 1 = 0 ∧ B 0 2 = 0 ∧ B 1 2 = 0 ∧ B 2 2 = 1 ∧ (B 0 0)^5 = (B 1 1)^8

theorem triangle_unit_pivots {B : Matrix (Fin 3) (Fin 3) ℂ} (h : Triangle B)
    (u : IsUnit B) : B 0 0 ≠ 0 ∧ B 1 1 ≠ 0 := by
  obtain ⟨h01,h02,h12,h22,_⟩ := h
  have hn := (B.isUnit_iff_isUnit_det.mp u).ne_zero
  simp only [Matrix.det_fin_three,h01,h02,h12,h22,mul_zero,zero_mul,mul_one,
    add_zero,sub_zero] at hn
  exact ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

private theorem entry (A B : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one,← add_assoc]
  rfl

theorem Triangle.mul {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (a : Triangle A) (b : Triangle B) : Triangle (A * B) := by
  obtain ⟨a01,a02,a12,a22,ap⟩ := a
  obtain ⟨b01,b02,b12,b22,bp⟩ := b
  simp [Triangle,entry,a01,a02,a12,a22,b01,b02,b12,b22,mul_pow,ap,bp]

theorem Triangle.inv {A : (Matrix (Fin 3) (Fin 3) ℂ)ˣ}
    (a : Triangle A.val) : Triangle (A⁻¹).val := by
  obtain ⟨p0,p1⟩ := triangle_unit_pivots a A.isUnit
  obtain ⟨a01,a02,a12,a22,ap⟩ := a
  let B := (A⁻¹).val
  have e (i j : Fin 3) : A.val i 0 * B 0 j + A.val i 1 * B 1 j + A.val i 2 * B 2 j =
      if i = j then 1 else 0 := by
    rw [← entry,show A.val * B = 1 from A.val_inv,Matrix.one_apply]
  have b01 : B 0 1 = 0 := by
    have f := e 0 1
    simp [a01,a02,p0] at f
    exact f
  have b02 : B 0 2 = 0 := by
    have f := e 0 2
    simp [a01,a02,p0] at f
    exact f
  have b12 : B 1 2 = 0 := by
    have f := e 1 2
    simp [a12,b02,p1] at f
    exact f
  have b22 : B 2 2 = 1 := by simpa [b02,b12,a22] using e 2 2
  have b00 : A.val 0 0 * B 0 0 = 1 := by simpa [a01,a02] using e 0 0
  have b11 : A.val 1 1 * B 1 1 = 1 := by simpa [b01,a12] using e 1 1
  refine ⟨b01,b02,b12,b22,?_⟩
  change (B 0 0)^5 = (B 1 1)^8
  apply mul_left_cancel₀ (pow_ne_zero 5 p0)
  rw [← mul_pow,b00,ap,← mul_pow,b11,one_pow,one_pow]

def triangleGroup : Subgroup (Matrix (Fin 3) (Fin 3) ℂ)ˣ where
  carrier := {g | Triangle g.val}
  one_mem' := by change Triangle 1; simp [Triangle]
  mul_mem' := fun a b => Triangle.mul a b
  inv_mem' := fun a => Triangle.inv a

theorem triangle_block : Triangle blockEight := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  change ((tau : ℂ)^8)^5 = ((tau : ℂ)^5)^8
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

theorem triangle_left : Triangle (leftEight 2) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  change ((2:ℂ)^8)^5 = ((2:ℂ)^5)^8
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

theorem Triangle.bar {A : Matrix (Fin 3) (Fin 3) ℂ} (h : Triangle A) :
    Triangle (A.map conj) := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp only [Triangle,Matrix.map_apply,a,b,c,d,map_zero,map_one,← map_pow,e,and_self]

end PeriodFactor.Numbers
