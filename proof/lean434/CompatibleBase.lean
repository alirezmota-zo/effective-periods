import BlockProjection

/-!
# Compatible algebraic comparison points

A finite invertible comparison point is acted on by algebraic right motions.
The action is transitive. A prescribed point of a subframe can therefore
be lifted by first choosing any comparison point upstairs and then lifting
a single correcting motion. This produces compatible choices along a tower.
-/
noncomputable section
namespace NumericalBridge
open MvPolynomial PeriodFactor.Numbers PeriodFactor.FiniteMotion ReflectionPoint
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

namespace Frame

/-- An invertible algebraic matrix satisfying all the comparison equations. -/
def Base (F : Frame) := {A : Matrix F.ι F.ι k // IsUnit A ∧ Point (flat F.B) (flat A)}

variable {F S L : Frame} {e : S.ι ↪ L.ι}

theorem base_nonempty (F : Frame) : Nonempty F.Base := by
  obtain ⟨A,hA,uA⟩ := unit_point F.orbit
  exact ⟨⟨A,uA,hA⟩⟩

/-- A motion sends an invertible algebraic point to another one. -/
def Base.act (A : F.Base) (m : F.Mot) : F.Base := by
  refine ⟨A.val * m.val, A.property.1.mul m.property.1, ?_⟩
  intro p hp
  obtain ⟨g,hg,eg⟩ := F.orbit.lift A.val A.property.2 A.property.1
  obtain ⟨t,ht,et⟩ := m.property.2
  have H := F.orbit.generic (g*t) (F.X.group.mul_mem hg ht) p hp
  rw [Units.val_mul,Matrix.mul_assoc,et,← Matrix.mul_assoc,eg,← Matrix.map_mul] at H
  apply (algebraMap k ℂ).injective
  rw [map_zero,← aeval_algebraMap_apply ℂ]
  exact H

/-- The unique possible motion from A to C is an algebraic right motion. -/
def Base.toMotion (A C : F.Base) : F.Mot := by
  have hu := (Matrix.isUnit_nonsing_inv_iff.mpr A.property.1).mul C.property.1
  refine ⟨A.val⁻¹ * C.val,hu,?_⟩
  apply of_translation F.orbit A.property.2 A.property.1 _ hu
  rw [A.val.mul_nonsing_inv_cancel_left _ (A.val.isUnit_iff_isUnit_det.mp A.property.1)]
  exact C.property.2

theorem Base.transitive (A C : F.Base) : A.act (A.toMotion C) = C := by
  apply Subtype.ext
  exact A.val.mul_nonsing_inv_cancel_left _ (A.val.isUnit_iff_isUnit_det.mp A.property.1)

theorem restrict_mul {I J : Type} [Fintype I] [Fintype J] (u : I ↪ J)
    (M N : Matrix J J k) (hz : ∀ i ∉ Set.range u, ∀ j, N i (u j) = 0) :
    (M * N).submatrix u u = M.submatrix u u * N.submatrix u u := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective u u.injective (fun a => M (u i) (u a) * N (u a) (u j))
    (fun b => M (u i) b * N b (u j)) ?_ (fun _ => rfl)
  intro l hl
  simp only [hz l hl j,mul_zero]

namespace Includes

theorem base_outside (h : S.Includes L e) (Y : L.Base) :
    ∀ i ∉ Set.range e, ∀ j, Y.val i (e j) = 0 := by
  intro i hi j
  have hy := Y.property.2 (MvPolynomial.X (i,e j)) (by rw [aeval_X]; exact h.outside i hi j)
  rw [aeval_X] at hy
  exact hy

def cutBase (h : S.Includes L e) (Y : L.Base) : S.Base := by
  refine ⟨Y.val.submatrix e e,?_,?_⟩
  · apply IsUnit.of_mul_eq_one_right ((Y.val⁻¹).submatrix e e)
    rw [← restrict_mul _ _ _ (h.base_outside Y),
      Y.val.nonsing_inv_mul (Y.val.isUnit_iff_isUnit_det.mp Y.property.1)]
    refine Matrix.ext fun i j => ?_
    simp [Matrix.one_apply,e.injective.eq_iff]
  · intro p hp
    let t : S.ι × S.ι → L.ι × L.ι := fun ij => (e ij.1,e ij.2)
    have ht : flat L.B ∘ t = flat S.B := by
      funext ij
      exact h.inside _ _
    have H := Y.property.2 (rename t p) (by rw [aeval_rename,ht]; exact hp)
    rw [aeval_rename] at H
    exact H

theorem surjBase (h : S.Includes L e) : Function.Surjective h.cutBase := by
  intro C
  obtain ⟨Y⟩ := base_nonempty L
  let A := h.cutBase Y
  let m := A.toMotion C
  obtain ⟨q,he,hz⟩ := h.lift m
  have eq : q.val.submatrix e e = m.val := Matrix.ext he
  refine ⟨Y.act q,?_⟩
  apply Subtype.ext
  change (Y.val * q.val).submatrix e e = C.val
  rw [restrict_mul _ _ _ hz,eq]
  exact congrArg Subtype.val (A.transitive C)

theorem base_inv_inside (h : S.Includes L e) (Y : L.Base) :
    (Y.val⁻¹).submatrix e e = (h.cutBase Y).val⁻¹ := by
  apply left_inv_eq_right_inv _ ((h.cutBase Y).val.mul_nonsing_inv
    ((h.cutBase Y).val.isUnit_iff_isUnit_det.mp (h.cutBase Y).property.1))
  change (Y.val⁻¹).submatrix e e * Y.val.submatrix e e = 1
  rw [← restrict_mul _ _ _ (h.base_outside Y),
    Y.val.nonsing_inv_mul (Y.val.isUnit_iff_isUnit_det.mp Y.property.1)]
  refine Matrix.ext fun i j => ?_
  simp [Matrix.one_apply,e.injective.eq_iff]

theorem base_inv_outside (h : S.Includes L e) (Y : L.Base) :
    ∀ i ∉ Set.range e, ∀ j, Y.val⁻¹ i (e j) = 0 := by
  let A := (h.cutBase Y).val
  have hu : A * A⁻¹ = 1 := A.mul_nonsing_inv
    (A.isUnit_iff_isUnit_det.mp (h.cutBase Y).property.1)
  have hc : (Y.val⁻¹).submatrix id e * A = (Y.val⁻¹ * Y.val).submatrix id e := by
    refine Matrix.ext fun i j => ?_
    change ((Y.val⁻¹).submatrix id e * Y.val.submatrix e e) i j = (Y.val⁻¹ * Y.val) i (e j)
    simp only [Matrix.submatrix_apply,Matrix.mul_apply,id_eq]
    refine Fintype.sum_of_injective e e.injective
      (fun a => Y.val⁻¹ i (e a) * Y.val (e a) (e j))
      (fun b => Y.val⁻¹ i b * Y.val b (e j)) ?_ (fun _ => rfl)
    intro l hl
    simp only [h.base_outside Y l hl j,mul_zero]
  rw [Y.val.nonsing_inv_mul (Y.val.isUnit_iff_isUnit_det.mp Y.property.1)] at hc
  have hm := congrArg (fun W => W * A⁻¹) hc
  simp only [Matrix.mul_assoc,hu,Matrix.mul_one] at hm
  intro i hi j
  change (Y.val⁻¹).submatrix id e i j = 0
  rw [hm,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hn : i ≠ e l := fun he => hi ⟨l,he.symm⟩
  simp [hn]

end Includes
end Frame

namespace FrameTower

def bases (T : FrameTower) : PointTower (fun n => (T.sys n).Base) where
  proj h := (T.ok h).cutBase
  proj_id n x := by
    apply Subtype.ext
    refine Matrix.ext fun i j => ?_
    change x.val (T.embed (le_refl n) i) (T.embed (le_refl n) j) = x.val i j
    rw [T.ident,T.ident]
  proj_comp h t x := by
    apply Subtype.ext
    refine Matrix.ext fun i j => ?_
    change x.val (T.embed (h.trans t) i) (T.embed (h.trans t) j) =
      x.val (T.embed t (T.embed h i)) (T.embed t (T.embed h j))
    rw [T.comp h t i,T.comp h t j]
  surj n := (T.ok (Nat.le_succ n)).surjBase

/-- A compatible tower of points extending any chosen comparison point. -/
theorem extend_base (T : FrameTower) {n : ℕ} (A : (T.sys n).Base) :
    ∃ b : T.bases.Limit, b.val n = A := T.bases.eval_surjective n A

theorem compatible_base (T : FrameTower) : Nonempty T.bases.Limit := by
  obtain ⟨A⟩ := Frame.base_nonempty (T.sys 0)
  obtain ⟨b,_⟩ := T.extend_base A
  exact ⟨b⟩

end FrameTower

#print axioms Frame.Includes.surjBase
#print axioms Frame.Includes.base_inv_inside
#print axioms Frame.Includes.base_inv_outside
#print axioms FrameTower.extend_base
#print axioms FrameTower.compatible_base

end NumericalBridge
