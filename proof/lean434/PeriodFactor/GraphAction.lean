import PeriodFactor.GraphTuple
import Mathlib.Data.Matrix.Block

/-! # Extending a comparison representation by a covariant observable -/
noncomputable section
namespace PeriodFactor.FiniteMotion
open Matrix
set_option maxHeartbeats 900000

variable {H ι κ K : Type*} [Group H] [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

structure Covariant (Y : H → Matrix κ κ K) where
  unit : IsUnit (Y 1)
  A : H → Matrix κ κ K
  law : ∀ g h, Y (g*h) = A g * Y h

namespace Covariant
variable {Y : H → Matrix κ κ K} (D : Covariant Y)

theorem cancel {M N : Matrix κ κ K} (h : M * Y 1 = N * Y 1)
    (hu : IsUnit (Y 1)) : M = N := by
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at h
  exact u.isUnit.mul_left_inj.mp h

theorem one : D.A 1 = 1 := by
  apply cancel _ D.unit
  rw [← D.law,one_mul,one_mul]

theorem mul (g h : H) : D.A (g*h) = D.A g * D.A h := by
  apply cancel _ D.unit
  rw [← D.law,Matrix.mul_assoc,← D.law,← D.law,mul_assoc]

def block (M : H →* Matrix ι ι K) :
    H →* Matrix (ι ⊕ κ) (ι ⊕ κ) K where
  toFun g := fromBlocks (M g) 0 0 (D.A g)
  map_one' := by rw [map_one,D.one,fromBlocks_one]
  map_mul' g h := by simp [map_mul,D.mul,fromBlocks_multiply]

def lift (M : H →* Matrix ι ι K) :
    H →* (Matrix (ι ⊕ κ) (ι ⊕ κ) K)ˣ where
  toFun g := ⟨D.block M g,D.block M g⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
    by rw [← map_mul,inv_mul_cancel,map_one]⟩
  map_one' := Units.ext (map_one (D.block M))
  map_mul' g h := Units.ext (map_mul (D.block M) g h)

theorem lift_val (M : H →* Matrix ι ι K) (g : H) :
    (D.lift M g : Matrix (ι ⊕ κ) (ι ⊕ κ) K) = fromBlocks (M g) 0 0 (D.A g) := rfl

end Covariant

variable {k : Type*} [Field k] [Algebra k K] {G : Subgroup (Matrix ι ι K)ˣ}
    {B : Matrix ι ι K} {r : κ × κ → MvPolynomial (ι × ι) k}

def taut (G : Subgroup (Matrix ι ι K)ˣ) : G →* Matrix ι ι K :=
  (Units.coeHom (Matrix ι ι K)).comp G.subtype

def observe (r : κ × κ → MvPolynomial (ι × ι) k) (B : Matrix ι ι K)
    (G : Subgroup (Matrix ι ι K)ˣ) (g : G) := obs r (taut G g * B)

variable (D : Covariant (observe r B G))

theorem Covariant.action (g : G) :
    (D.lift (taut G) g : Matrix (ι ⊕ κ) (ι ⊕ κ) K) * graphMat r B =
      graphMat r (taut G g * B) := by
  have h := D.law g 1
  rw [mul_one] at h
  simp only [observe,map_one,one_mul] at h
  simp only [D.lift_val,graphMat,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,
    add_zero,h]

theorem Covariant.orbit (O : MatrixOrbit k B G) :
    MatrixOrbit k (graphMat r B) (D.lift (taut G)).range where
  unit := by
    have h := D.unit
    simp only [observe,map_one,one_mul] at h
    rw [graphMat,isUnit_iff_isUnit_det,det_fromBlocks_zero₂₁]
    exact (B.isUnit_iff_isUnit_det.mp O.unit).mul ((obs r B).isUnit_iff_isUnit_det.mp h)
  lift Q hQ hu := by
    obtain ⟨A,hA,ua,eq⟩ := graph_lift hQ hu
    obtain ⟨g,hg,e⟩ := O.lift A hA ua
    refine ⟨_,⟨⟨g,hg⟩,rfl⟩,?_⟩
    rw [D.action,eq,← e]
    rfl
  generic g hg := by
    obtain ⟨u,rfl⟩ := hg
    rw [D.action]
    exact graph_generic r (O.generic u.val u.property)

end PeriodFactor.FiniteMotion
