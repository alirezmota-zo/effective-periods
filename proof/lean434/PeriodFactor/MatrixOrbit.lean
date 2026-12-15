import PeriodFactor.OrbitDensity
import PeriodFactor.Ternary

/-!
# Two consequences of a matrix orbit description

Only the invertible ground-field points need to lift to the orbit.
Ternary closure follows from multiplication and inversion in the group.
Density extends preservation by a left motion to singular points.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial

structure MatrixOrbit (k : Type*) [Field k] {K ι : Type*} [Field K] [Algebra k K]
    [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K) (G : Subgroup (Matrix ι ι K)ˣ) : Prop where
  unit : IsUnit B
  lift : ∀ Q : Matrix ι ι k, Point (flat B) (flat Q) → IsUnit Q →
    ∃ g ∈ G, (g : Matrix ι ι K) * B = Q.map (algebraMap k K)
  generic : ∀ g ∈ G, ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
    aeval (flat ((g : Matrix ι ι K) * B)) p = 0

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι K} {G : Subgroup (Matrix ι ι K)ˣ}

theorem MatrixOrbit.ternary (h : MatrixOrbit k B G) : Ternary k B := by
  intro Q R hQ hR uQ uR p hp
  obtain ⟨g,hg,eg⟩ := h.lift Q hQ uQ
  obtain ⟨f,hf,ef⟩ := h.lift R hR uR
  have e : Q * (Q⁻¹ * R) = R := Q.mul_nonsing_inv_cancel_left R (Q.isUnit_iff_isUnit_det.mp uQ)
  have eq : (↑(g⁻¹ * f) : Matrix ι ι K) * B = B * (Q⁻¹ * R).map (algebraMap k K) := by
    rw [Units.val_mul,mul_assoc,ef,← e,Matrix.map_mul,← eg,← mul_assoc,← mul_assoc,
      Units.inv_mul,one_mul,e]
  rw [← eq]
  exact h.generic _ (G.mul_mem (G.inv_mem hg) hf) p hp

theorem MatrixOrbit.left [IsAlgClosed k] {L : (Matrix ι ι K)ˣ}
    (h : MatrixOrbit k B G) (hL : L ∈ G) :
    ∀ Q : Matrix ι ι k, Point (flat B) (flat Q) →
      ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
        aeval (flat ((L : Matrix ι ι K) * Q.map (algebraMap k K))) p = 0 := by
  apply left_dense h.unit
  intro Q hQ uQ p hp
  obtain ⟨g,hg,eg⟩ := h.lift Q hQ uQ
  rw [← eg,← mul_assoc]
  exact h.generic (L*g) (G.mul_mem hL hg) p hp

end PeriodFactor.FiniteMotion
