import PeriodFactor.HarmonicFrame
import PeriodFactor.GaloisSeparation

/-! # Logarithm coordinates at two evaluations of the period ring -/
noncomputable section
namespace PeriodFactor.Numbers
open ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

def Agree (φ ψ : P →ₐ[k] ℂ) : Subalgebra k ℂ :=
  (AlgHom.equalizer φ ψ).map P.val

theorem agree {φ ψ : P →ₐ[k] ℂ} {a : P} :
    (a : ℂ) ∈ Agree φ ψ ↔ φ a = ψ a := by
  constructor
  · rintro ⟨x,hx,he⟩
    have h : x = a := Subtype.ext he
    exact h ▸ (show φ x = ψ x from hx)
  exact fun h => ⟨a,h,rfl⟩

theorem tau_cne : (tau : ℂ) ≠ 0 := fun e => tau_ne_zero (Subtype.ext e)

namespace GeneratingFrame
variable (G : GeneratingFrame)

def logVal (j : ↥G.L) : P :=
  ⟨j, G.R_mem (Or.inl (Or.inl j.property))⟩

theorem ratios :
    LinearIndependent ℚ (fun j : Option ↥G.L => j.elim (1 : ℂ) (fun x => (x : ℂ)/(tau : ℂ))) := by
  let f : Option ↥G.L → ↥(insert (tau : ℂ) G.L) :=
    fun j => j.elim ⟨_,Or.inl rfl⟩ (fun x => ⟨x,Or.inr x.property⟩)
  have hi : Function.Injective f := by
    rintro (_|x) (_|y) h
    · rfl
    · have e : (tau : ℂ) = y := congrArg Subtype.val h
      exact (G.omitTau (e.symm ▸ y.property)).elim
    · have e : (x : ℂ) = tau := congrArg Subtype.val h
      exact (G.omitTau (e ▸ x.property)).elim
    · have e : (x : ℂ) = (y : ℂ) := congrArg (fun a : ↥(insert (tau : ℂ) G.L) => (a : ℂ)) h
      exact congrArg some (Subtype.ext e)
  let d := LinearMap.mulRight ℚ (tau : ℂ)⁻¹
  have hd : LinearMap.ker d = ⊥ := LinearMap.ker_eq_bot.mpr
    (fun _ _ h => mul_right_cancel₀ (inv_ne_zero tau_cne) h)
  have e : (fun j : Option ↥G.L => j.elim (1 : ℂ) (fun x => (x : ℂ)/(tau : ℂ))) =
      d ∘ ((fun x : ↥(insert (tau : ℂ) G.L) => (x : ℂ)) ∘ f) := by
    funext j
    cases j with
    | none => exact (mul_inv_cancel₀ tau_cne).symm
    | some j => exact div_eq_mul_inv _ _
  rw [e]
  exact (G.indep.comp f hi).map' d hd

end GeneratingFrame
end PeriodFactor.Numbers

namespace PeriodFactor.Numbers.GeneratingFrame
noncomputable section
variable (G : GeneratingFrame)
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1300000

/-- Only the parameter 2 is needed for the logarithm stage. -/
theorem log_independent (F : (ℂ ≃ₐ[ℚ] ℂ) → P →ₐ[k] ℂ)
    (ht : ∀ σ, F σ tau = 2 * (tau : ℂ))
    (hy : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (j : ↥G.L), F σ (G.logVal j) =
      (j : ℂ) + σ ((j : ℂ)/(tau : ℂ)) * (tau : ℂ)) :
    LinearIndependent k (fun j : ↥G.L =>
      (Algebra.adjoin k {(tau : ℂ)}).toSubmodule.mkQ (j : ℂ)) := by
  let S := Algebra.adjoin k {(tau : ℂ)}
  refine linearIndependent_iff.mpr fun c hc => ?_
  let b : P := ∑ j ∈ c.support, c j • G.logVal j
  have hb : (b : ℂ) ∈ S := by
    change P.val b ∈ S
    apply (Submodule.Quotient.mk_eq_zero S.toSubmodule).mp
    change S.toSubmodule.mkQ (P.val b) = 0
    simp only [b,map_sum,map_smul]
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at hc
    exact hc
  have calcF (σ : ℂ ≃ₐ[ℚ] ℂ) :
      F σ b = (b : ℂ) +
        (∑ j ∈ c.support, (c j : ℂ) * σ ((j : ℂ)/(tau : ℂ))) * (tau : ℂ) := by
    change F σ b = P.val b + _
    simp only [b,map_sum,map_smul,hy,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change c j • ((j : ℂ) + _) = c j • (j : ℂ) + _
    rw [smul_add,Algebra.smul_def (c j) (_ * _),mul_assoc]
    rfl
  apply varying _ G.ratios c
  intro σ
  let e : ℂ ≃ₐ[ℚ] ℂ := 1
  have he : S ≤ Agree (F σ) (F e) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (agree.mpr ((ht σ).trans (ht e).symm)))
  have h := agree.mp (he hb)
  rw [calcF,calcF] at h
  exact mul_right_cancel₀ tau_cne (add_left_cancel h)

end
end PeriodFactor.Numbers.GeneratingFrame
