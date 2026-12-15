import BlockProjection

/-! # The group of algebraic symmetries of each frame -/
noncomputable section
namespace NumericalBridge.Frame
open PeriodFactor.Numbers PeriodFactor.FiniteMotion ReflectionPoint
set_option maxHeartbeats 1800000
variable {S L F : Frame} {e : S.ι ↪ L.ι}
namespace Mot
theorem ext {x y : F.Mot} (h : x.val = y.val) : x = y := Subtype.ext h
instance : One F.Mot := ⟨⟨1,isUnit_one,1,F.X.group.one_mem,by
  rw [Units.val_one,Matrix.one_mul,Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one]⟩⟩
instance : Mul F.Mot where
  mul x y := ⟨x.val * y.val,x.property.1.mul y.property.1,by
    obtain ⟨a,ha,ea⟩ := x.property.2
    obtain ⟨b,hb,eb⟩ := y.property.2
    exact ⟨a*b,F.X.group.mul_mem ha hb,by
      rw [Units.val_mul,Matrix.mul_assoc,eb,← Matrix.mul_assoc,ea,Matrix.mul_assoc,
        Matrix.map_mul]⟩⟩
instance : Inv F.Mot where
  inv x := ⟨x.val⁻¹,by
    have he := x.val.nonsing_inv_mul (x.val.isUnit_iff_isUnit_det.mp x.property.1)
    exact IsUnit.of_mul_eq_one _ he,by
    obtain ⟨a,ha,ea⟩ := x.property.2
    refine ⟨a⁻¹,F.X.group.inv_mem ha,?_⟩
    have he := x.val.mul_nonsing_inv (x.val.isUnit_iff_isUnit_det.mp x.property.1)
    calc
      _ = (↑a⁻¹ : Matrix F.ι F.ι ℂ) * (F.B * (x.val * x.val⁻¹).map (algebraMap k ℂ)) := by
        rw [he,Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one]
      _ = _ := by
        rw [Matrix.map_mul, ← Matrix.mul_assoc F.B,← ea,← Matrix.mul_assoc,← Matrix.mul_assoc,
          Units.inv_mul, Matrix.one_mul]⟩

@[simp] theorem val_one : (1 : F.Mot).val = 1 := rfl
@[simp] theorem val_mul (x y : F.Mot) : (x*y).val = x.val * y.val := rfl
@[simp] theorem val_inv (x : F.Mot) : (x⁻¹).val = x.val⁻¹ := rfl
instance : Group F.Mot where
  mul_assoc a b c := ext (mul_assoc a.val b.val c.val)
  one_mul a := ext (one_mul a.val)
  mul_one a := ext (mul_one a.val)
  inv_mul_cancel a := ext (a.val.nonsing_inv_mul (a.val.isUnit_iff_isUnit_det.mp a.property.1))

def left (x : F.Mot) : F.X.group := ⟨x.property.2.choose,x.property.2.choose_spec.1⟩
theorem acts (x : F.Mot) :
    x.left.val.val * F.B = F.B * x.val.map (algebraMap k ℂ) := x.property.2.choose_spec.2

def rep (F : Frame) : F.Mot →* F.X.group where
  toFun := left
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    apply F.orbit.unit.mul_left_inj.mp
    rw [acts,val_one,Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_one]
    exact (one_mul _).symm
  map_mul' x y := by
    apply Subtype.ext
    apply Units.ext
    apply F.orbit.unit.mul_left_inj.mp
    change (x*y).left.val.val * F.B = (x.left.val * y.left.val).val * F.B
    rw [acts,val_mul,Matrix.map_mul,Units.val_mul,Matrix.mul_assoc,acts,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,acts]

end Mot

theorem Includes.down (h : S.Includes L e) (m : L.Mot) :
    (IsUnit (m.val.submatrix e e) ∧ Right S.B S.X.group
        ((m.val.submatrix e e).map (algebraMap k ℂ))) ∧
    ∀ i ∉ Set.range e, ∀ j, m.val i (e j) = 0 := by
  obtain ⟨σ,hσ⟩ := L.extend_motion m
  obtain ⟨V,u,hV,hv⟩ := S.transform σ
  obtain ⟨he,hz⟩ := h.transport σ hσ hv
  have hd : (m.val.submatrix e e).map (algebraMap k ℂ) = V := Matrix.ext he
  refine ⟨⟨?_,by rw [hd]; exact hV⟩,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro ha
    rw [← hd, Matrix.isUnit_iff_isUnit_det] at u
    change IsUnit ((algebraMap k ℂ).mapMatrix (m.val.submatrix e e)).det at u
    rw [← RingHom.map_det,ha,map_zero] at u
    exact u.ne_zero rfl
  intro i hi j
  exact (algebraMap k ℂ).injective ((hz i hi j).trans (map_zero _).symm)

def Includes.cut (h : S.Includes L e) (m : L.Mot) : S.Mot :=
  ⟨m.val.submatrix e e, (h.down m).1⟩

theorem Includes.surj (h : S.Includes L e) : Function.Surjective h.cut := by
  intro x
  obtain ⟨q,hq,_⟩ := h.lift x
  exact ⟨q,Mot.ext (Matrix.ext hq)⟩

end NumericalBridge.Frame
