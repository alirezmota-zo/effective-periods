import PeriodFactor.TriplePoint
import PeriodFactor.ThreeRows
import PeriodFactor.Cover

/-!
# A shift from a pair of points agreeing on the two lower rows
-/

namespace PeriodFactor.FiniteMotion
open MvPolynomial

theorem triple_shift {k K ι : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K} {G : Subgroup (Matrix ι ι K)ˣ}
    {i m j : ι} (O : MatrixOrbit k B G) (h : ThreeRows B i m j)
    (him : i ≠ m) (hji : j ≠ i) (hjm : j ≠ m)
    (ht : B i i ≠ 0) (hm : B m m ≠ 0)
    (p : (Matrix ι ι K)ˣ) (hp : p ∈ G)
    (h1 : ∀ l, ((p : Matrix ι ι K) * B) i l = B i l)
    (h2 : ∀ l, ((p : Matrix ι ι K) * B) m l = B m l)
    (h3 : ((p : Matrix ι ι K) * B) j i ≠ B j i) :
    Shift k (flat B) (B j i) := by
  obtain ⟨Q,R,hQ,hR,uQ,uR,hi,hm',hne⟩ :=
    joint_points k (O.generic p hp) O.unit (p.isUnit.mul O.unit) h1 h2 h3
  have hu : IsUnit (Q⁻¹ * R) := (Matrix.isUnit_nonsing_inv_iff.mpr uQ).mul uR
  obtain ⟨L,hL,e⟩ := right_matrix B (Q⁻¹ * R) hu
  refine ⟨L,X (j,i),R j i - Q j i,hL,?_,aeval_X _ _,sub_ne_zero.mpr hne,?_⟩
  · intro q hq
    rw [e]
    exact O.ternary Q R hQ hR uQ uR q hq
  · rw [aeval_X,e]
    exact h.motion hQ uQ him hji hjm ht hm hi hm'

end PeriodFactor.FiniteMotion
