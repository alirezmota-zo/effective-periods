import PeriodFactor.OAIChart

/-!
# A right comparison torsor gives a left matrix orbit

The premise is equality of the locus over k in the two-coordinate
chart with the right torsor of the comparison point. The conclusion
keeps only entries of the inverse comparison matrix and the lifting
test at invertible k-points.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial FiniteMotion
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {A : (Matrix ι ι ℂ)ˣ} {G : Subgroup (Matrix ι ι ℂ)ˣ}

def KGeneric (A : (Matrix ι ι ℂ)ˣ) (G : Subgroup (Matrix ι ι ℂ)ˣ) : Prop :=
  ∀ B : (Matrix ι ι ℂ)ˣ, (∀ p : MvPolynomial (Bool × ι × ι) k,
    aeval (glEntries A) p = 0 → aeval (glEntries B) p = 0) ↔ A⁻¹ * B ∈ G

theorem kGeneric_iff :
    KGeneric A G ↔
      {B : (Matrix ι ι ℂ)ˣ | ∀ p : MvPolynomial (Bool × ι × ι) k,
        aeval (glEntries A) p = 0 → aeval (glEntries B) p = 0} =
      {B : (Matrix ι ι ℂ)ˣ | A⁻¹ * B ∈ G} :=
  ⟨fun h => Set.ext h,fun h B => Set.ext_iff.mp h B⟩

theorem KGeneric.inverse (h : KGeneric A G) (B : (Matrix ι ι ℂ)ˣ) :
    (∀ p : MvPolynomial (ι × ι) k, aeval (flat (A⁻¹).val) p = 0 →
      aeval (flat B.val) p = 0) ↔ B * A ∈ G := by
  have e := (glEntries_inverse_iff A B⁻¹).symm.trans (h B⁻¹)
  rw [inv_inv,← mul_inv_rev,G.inv_mem_iff] at e
  exact e

theorem KGeneric.orbit (h : KGeneric A G) : MatrixOrbit k (A⁻¹).val G := by
  refine ⟨(A⁻¹).isUnit,?_,?_⟩
  · intro Q hQ uQ
    let B := (uQ.map (algebraMap k ℂ).mapMatrix).unit
    have hg : B * A ∈ G := by
      apply (h.inverse B).mp
      intro p hp
      change aeval (algebraMap k ℂ ∘ flat Q) p = _
      rw [aeval_algebraMap_apply ℂ (flat Q) p,hQ _ hp,map_zero]
    refine ⟨B*A,hg,?_⟩
    change ((B*A)*A⁻¹).val = _
    rw [mul_inv_cancel_right]
    rfl
  · intro g hg
    exact (h.inverse (g*A⁻¹)).mpr (by rwa [inv_mul_cancel_right])

end PeriodFactor.Numbers
