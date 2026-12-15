import ArchPure
import PeriodFactor.GaloisSeparation

noncomputable section
namespace PeriodFactor.Numbers.Arch
open OAI.NumberTheory.Transcendence.Groups Matrix Galois

def restrict : GalC →* AutK where
  toFun σ := liftΓ ((Fixes.rat σ).algEquiv.toAlgHom.comp inclusion)
  map_one' := AlgEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => Subtype.ext rfl

theorem restrict_val (σ : GalC) (z : k) : (restrict σ z : ℂ) = σ (z : ℂ) := rfl

theorem restrict_surj : Function.Surjective restrict := by
  intro τ
  obtain ⟨σ,h⟩ := extend_algebraic_aut τ
  exact ⟨σ.toRingEquiv, AlgEquiv.ext fun z => Subtype.ext (h z)⟩

theorem restrict_cc : restrict cc = conjK := AlgEquiv.ext fun _ => Subtype.ext rfl

theorem lift_embed (σ : GalC) : liftΓ (embed ((restrict σ)⁻¹)) = (restrict σ)⁻¹ :=
  AlgEquiv.ext fun _ => Subtype.ext rfl

theorem lift_embed_symm (σ : GalC) : (liftΓ (embed ((restrict σ)⁻¹))).symm = restrict σ := by
  rw [lift_embed]
  rfl

end PeriodFactor.Numbers.Arch
