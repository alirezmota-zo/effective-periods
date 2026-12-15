import MotionTower
import FrameTwist

/-! # Diagonalizing all twists from a single algebraic eigenbasis -/
noncomputable section
namespace NumericalBridge.Frame
open PeriodFactor.Numbers PeriodFactor.FiniteMotion ReflectionPoint
open PeriodFactor.Numbers.Galois Matrix
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 260000

def diag {ι : Type} [DecidableEq ι] (w : ι → ℕ) : Matrix ι ι k :=
  diagonal (fun j => (2:k)^w j)

variable {F : Frame}
def turn (p : F.Base) (d : F.Mot) (γ : Γ) (u : F.Mot) :=
  u * p.directed γ d * u⁻¹

structure Eigen (d : F.Mot) where
  a : Matrix F.ι F.ι k
  unit : IsUnit a
  w : F.ι → ℕ
  eqn : d.val = a * diag w * a⁻¹

namespace Eigen
variable {d : F.Mot} (r : Eigen d) (p : F.Base) (γ : Γ) (u : F.Mot)

def basis := u.val * p.val⁻¹ * (p.val * r.a).map (liftΓ γ).symm

theorem basis_unit : IsUnit (r.basis p γ u) := by
  have hp := isUnit_nonsing_inv_iff.mpr p.property.1
  exact (u.property.1.mul hp).mul ((p.property.1.mul r.unit).map
    (liftΓ γ).symm.toRingEquiv.toRingHom.mapMatrix)

theorem basis_default (ha : r.a = 1) :
    r.basis p inclusion u = u.val := by
  have he : liftΓ inclusion = 1 := by ext z; rfl
  rw [basis,ha,he,Matrix.mul_one]
  exact p.val.nonsing_inv_mul_cancel_right _ (p.val.isUnit_iff_isUnit_det.mp p.property.1)

theorem relation (σ : AutK) :
    (p.directed (embed σ⁻¹) d).val * (p.val⁻¹ * (p.val * r.a).map σ) =
      p.val⁻¹ * (p.val * r.a).map σ * diag r.w := by
  have hs : (liftΓ (embed σ⁻¹)).symm = σ := by
    have hu : liftΓ (embed σ⁻¹) = σ⁻¹ := AlgEquiv.ext fun _ => Subtype.ext rfl
    rw [hu]; rfl
  have hp := p.val.isUnit_iff_isUnit_det.mp p.property.1
  have hd : (diag r.w).map σ = diag r.w := by
    rw [diag,diagonal_map (map_zero _)]
    simp only [map_pow,map_ofNat]
  have hv : p.val * d.val * p.val⁻¹ * (p.val * r.a) = p.val * r.a * diag r.w := by
    rw [← Matrix.mul_assoc,p.val.nonsing_inv_mul_cancel_right _ hp,r.eqn,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,
      r.a.nonsing_inv_mul_cancel_right _ (r.a.isUnit_iff_isUnit_det.mp r.unit)]
  rw [Base.directed,hs,Base.twist_val,← Matrix.mul_assoc,
    p.val.mul_nonsing_inv_cancel_right _ hp,Matrix.mul_assoc,← Matrix.map_mul,hv,
    Matrix.map_mul (M := diag r.w),hd,Matrix.mul_assoc]


theorem diagonalize : (turn p d γ u).val =
    r.basis p γ u * diag r.w * (r.basis p γ u)⁻¹ := by
  let σ := (liftΓ γ).symm
  have hh : embed σ⁻¹ = γ := AlgHom.ext fun _ => rfl
  have e := r.relation p σ
  rw [hh] at e
  apply (r.basis_unit p γ u).mul_left_inj.mp
  rw [(r.basis p γ u).nonsing_inv_mul_cancel_right _
    ((r.basis p γ u).isUnit_iff_isUnit_det.mp (r.basis_unit p γ u))]
  let X := p.val⁻¹ * (p.val * r.a).map σ
  have hq : r.basis p γ u = u.val * X := Matrix.mul_assoc _ _ _
  rw [hq,turn,Mot.val_mul,Mot.val_inv,Mot.val_mul,
    ← Matrix.mul_assoc,u.val.nonsing_inv_mul_cancel_right _
      (u.val.isUnit_iff_isUnit_det.mp u.property.1),Matrix.mul_assoc]
  change u.val * ((p.directed γ d).val * X) = _
  rw [Matrix.mul_assoc u.val X]
  exact congrArg (u.val * ·) e

end Eigen
end NumericalBridge.Frame
#print axioms NumericalBridge.Frame.Eigen.diagonalize
