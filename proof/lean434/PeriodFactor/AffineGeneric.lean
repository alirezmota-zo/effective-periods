import PeriodFactor.ConjugateClosure
import PeriodFactor.MatrixOrbit

/-! # From the affine closure of the inverse comparison point to its matrix orbit -/

noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial FiniteMotion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def InverseGeneric (B : Matrix ι ι ℂ) (G : Subgroup (Matrix ι ι ℂ)ˣ) : Prop :=
  ∀ X : Matrix ι ι ℂ, IsUnit X →
    ((∀ p : MvPolynomial (ι × ι) ℂ, (∀ σ : ℂ ≃ₐ[k] ℂ, aeval (σ ∘ flat B) p = 0) →
      aeval (flat X) p = 0) ↔ ∃ g ∈ G, (g : Matrix ι ι ℂ) * B = X)

theorem InverseGeneric.orbit {B : Matrix ι ι ℂ} {G : Subgroup (Matrix ι ι ℂ)ˣ}
    (h : InverseGeneric B G) (hb : IsUnit B) : MatrixOrbit k B G := by
  refine ⟨hb,?_,?_⟩
  · intro Q hQ uQ
    apply (h _ (uQ.map (algebraMap k ℂ).mapMatrix)).mp
    intro p hp
    exact conj_closure hQ p hp
  · intro g hg p hp
    have he := (h _ (g.isUnit.mul hb)).mpr ⟨g,hg,rfl⟩
    rw [← aeval_map_algebraMap ℂ]
    apply he
    intro σ
    rw [aeval_map_algebraMap]
    have e := congrArg σ.toAlgHom hp
    rw [comp_aeval_apply,map_zero] at e
    exact e

end PeriodFactor.Numbers
