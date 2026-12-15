import PeriodFactor.GlobalWeight
import PeriodFactor.FromHodge
import PeriodFactor.ExplicitDivisor
import PeriodFactor.PointShifts

/-!
# Numerical application and exact outstanding inputs
-/
noncomputable section
namespace PeriodFactor

namespace PositiveDegree
variable {A : Type*} [CommRing A] [IsDomain A] (D : PositiveDegree A)

theorem one : D.deg 1 = 0 := by
  have e := D.mul 1 1 (by simp)
  rw [one_mul] at e
  omega

theorem unit {a : A} (h : IsUnit a) : D.deg a = 0 := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
  have e := D.mul a b (by rw [hb]; exact one_ne_zero)
  rw [hb,D.one] at e
  omega

omit [IsDomain A] in
theorem bound {a : A} (ha : a ≠ 0) : FactorBound a (D.deg a) := by
  intro l hl hs
  subst a
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.prod_cons] at ha
    have hp := D.positive b (left_ne_zero_of_mul ha) (hs b (by simp))
    have hr := ih (fun c h => hs c (List.mem_cons_of_mem _ h)) (right_ne_zero_of_mul ha)
    rw [List.prod_cons,List.length_cons,D.mul _ _ ha]
    omega

end PositiveDegree

namespace Numbers
open FiniteMotion
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

def BoundedPeriods : Prop :=
  ∃ D : PositiveDegree P, ∀ a : P, a ≠ 0 → FactorBound a (D.deg a) ∧
    (¬ IsUnit a → ∃ l : List P, l.prod = a ∧ (∀ b ∈ l, Irreducible b) ∧ l.length ≤ D.deg a)

theorem bounded_of_tower {I : Type} [Nonempty I] {F : I → WeightFrame k ℂ}
    (H : WeightTower P F) : BoundedPeriods := by
  obtain ⟨D,_⟩ := H.degree
  exact ⟨D,fun _ ha => ⟨D.bound ha,(D.bound ha).atoms⟩⟩

theorem degree_two_of_tower {I : Type} [Nonempty I] {F : I → WeightFrame k ℂ}
    (H : WeightTower P F) (i : I) (h : (F i).Presents (tau : ℂ) 2)
    {a b : P} (he : a*b = tau) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
    ∃ D : PositiveDegree P, D.deg tau = 2 ∧ D.deg a = 1 ∧ D.deg b = 1 ∧
      Irreducible a ∧ Irreducible b := by
  obtain ⟨D,hD⟩ := H.degree
  have hu := hD tau 2 i h
  have hn : a*b ≠ 0 := by rw [he]; exact tau_ne_zero
  have hm := D.mul a b hn
  rw [he] at hm
  have h₁ := D.positive a (left_ne_zero_of_mul hn) ha
  have h₂ := D.positive b (right_ne_zero_of_mul hn) hb
  have e : D.deg tau = 2 := by omega
  have hfb := D.bound tau_ne_zero
  rw [e] at hfb
  exact ⟨D,e,by omega,by omega,hfb.two he.symm ha hb⟩

structure PointFamily (B : Subalgebra k ℂ) (σ : Type) where
  y : σ → P
  shifts : PointShifts y
  image : (P.val.comp (present k tau y)).range = B

theorem target_of_point_families {I σ ρ : Type} (D : HodgeData I)
    (S : PointFamily zetaLog σ) (T : PointFamily iterated ρ) (n : Named S.y) : Target := by
  apply target_of_hodge D
  obtain ⟨Q,h⟩ := S.shifts.coordinates S.image
  obtain ⟨Q',_⟩ := T.shifts.coordinates T.image
  exact ⟨σ,ρ,⟨Q,h.symm ▸ n⟩,⟨Q'⟩⟩

end Numbers
end PeriodFactor
