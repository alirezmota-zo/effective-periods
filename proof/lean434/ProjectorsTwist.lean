import ProjectorsFinite

/-! # Recovering the unipotent conjugator between Galois-twisted splittings -/
noncomputable section
namespace NumericalBridge.Projectors
open PeriodFactor.Numbers ReflectionPoint OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {F : Frame} {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset ℕ}
    (σ : ℂ ≃ₐ[k] ℂ)

theorem right_mul {U V : Matrix F.ι F.ι ℂ} (hu : Right F.B F.X.group U)
    (hv : Right F.B F.X.group V) : Right F.B F.X.group (U*V) := by
  obtain ⟨a,ha,ea⟩ := hu
  obtain ⟨b,hb,eb⟩ := hv
  exact ⟨a*b,F.X.group.mul_mem ha hb,by
    rw [Units.val_mul, Matrix.mul_assoc, eb, ← Matrix.mul_assoc, ea, Matrix.mul_assoc]⟩

theorem right_map {U : Matrix F.ι F.ι ℂ} (h : Right F.B F.X.group U) :
    Right F.B F.X.group (U.map σ) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨V,_,⟨b,hb,eb⟩,ev⟩ := F.transform σ
  rw [← eb] at ev
  have ht : twist σ.toRingEquiv a ∈ F.X.group :=
    F.X.definedOver_group σ.toRingEquiv (by intro r; simp) ha
  refine ⟨b⁻¹ * (twist σ.toRingEquiv a * b), F.X.group.mul_mem
    (F.X.group.inv_mem hb) (F.X.group.mul_mem ht hb), ?_⟩
  apply b.isUnit.mul_right_inj.mp
  rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel_left,
    Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc b.val, ← ev]
  change a.val.map σ * F.B.map σ = F.B.map σ * U.map σ
  rw [← Matrix.map_mul, ea, Matrix.map_mul]

namespace Split
variable (A : Split ι s)

def map : Split ι s where
  P i := (A.P i).map σ
  complete := by
    change ∑ i ∈ s, σ.toRingEquiv.toRingHom.mapMatrix (A.P i) = 1
    rw [← map_sum, A.complete, map_one]
  ortho i hi j hj := by
    rw [← Matrix.map_mul, A.ortho i hi j hj]
    split <;> simp

theorem mu_map (t : ℂ) : (A.map σ).mu (σ t) = (A.mu t).map σ := by
  refine Matrix.ext fun i j => ?_
  simp [mu, map, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem reverse (h : ∀ τ : ℂ ≃ₐ[k] ℂ, A.Preserves (A.map τ)) :
    (A.map σ).Preserves A := by
  intro i hi j hj hij
  have hx := congrArg (fun M : Matrix ι ι ℂ => M.map σ) (h σ.symm i hi j hj hij)
  simpa [map, Matrix.map_mul, Matrix.map_map, Function.comp_def] using hx

/-- For a filtration defined over k the transition is unipotent, lies in the
right group and intertwines the full cocharacters. -/
theorem twist_conjugate (D : Split F.ι s)
    (h : ∀ τ : ℂ ≃ₐ[k] ℂ, D.Preserves (D.map τ))
    (hm : ∀ t : ℂ, t ≠ 0 → Right F.B F.X.group (D.mu t)) (τ : ℂ ≃ₐ[k] ℂ) :
    let Y := D.changeBasis (D.map τ)
    IsUnit Y ∧ Right F.B F.X.group Y ∧ IsNilpotent (Y - 1) ∧
      Y * D.mu 2 * Y⁻¹ = (D.mu 2).map τ := by
  let E := D.map τ
  have hr : E.Preserves D := D.reverse τ h
  refine ⟨D.change_unit E (h τ) hr, ?_, D.nilpotent E (h τ) hr, ?_⟩
  · rw [← D.curve_zero E (h τ)]
    apply right_zero _ _ (D.curve_continuous E) (E.curve_continuous D)
      (D.curve_inv E (h τ) hr) (E.curve_inv D hr (h τ))
    intro z hz
    rw [D.curve_ne E (h τ) hz]
    apply right_mul _ (hm _ (inv_ne_zero hz))
    have he := right_map τ (hm (τ.symm z) (by simpa using hz))
    rw [← D.mu_map, AlgEquiv.apply_symm_apply] at he
    exact he
  rw [D.conjugate E (h τ) hr, ← D.mu_map, map_ofNat]

#print axioms twist_conjugate
end Split
end NumericalBridge.Projectors
