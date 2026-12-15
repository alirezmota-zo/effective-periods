import GlueGrading
import PeriodFactor.HodgeLabels
import CMRotation

/-!
# CM witnesses from one evaluation of each grading

In the homological matrix convention the frame transforms on the right.
Twisting each rotation by an inverse embedding lift brings every
eigenvector back to the same algebraic column. Invertibility is needed
only over the complex numbers. One nonzero period then works for all the
doubling operators at once.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Matrix Galois NumberField OrbitRead HodgeWords

variable {I : Type}

/-- Effective frames are required only at parameter two. -/
def CMFrames (F : I → P →ₐ[k] P) (label : I → Γ) : Prop :=
  ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ m : Places K → ℕ, CM.Weight placeConj 1 m →
    ∃ B : Matrix (CMIndex K) (CMIndex K) P, IsUnit (B.map P.val) ∧
      ∀ i, B.map (P.val.comp (F i)) =
        B.map P.val * (rotate (cmJ m) 2).map (cmLift (label i))

namespace CMFrames

variable {F : I → P →ₐ[k] P} {label : I → Γ}
variable {K : IntermediateField ℚ k} [NumberField K] {m : Places K → ℕ}

theorem cm_eigen (hm : CM.Weight placeConj 1 m) (γ : Γ) :
    (rotate (cmJ m) 2).map (cmLift γ) *ᵥ (algebraMap k ℂ ∘ (K.val ∘ cmBasis K)) =
      ((2:ℂ)^m (restrict K γ)) • (algebraMap k ℂ ∘ (K.val ∘ cmBasis K)) := by
  let x := restrict K γ
  let v := x ∘ cmBasis K
  let f := (cmLift γ).toRingHom
  have hf : f ∘ v = algebraMap k ℂ ∘ (K.val ∘ cmBasis K) :=
    funext fun j => cmLift_apply γ (cmBasis K j).val
  have hv := rotate_eigen (cmJ m) v 2 (m x) (by have := hm x; omega) (cmJ_eigen m x)
  change (rotate (cmJ m) 2).map f *ᵥ _ = _
  rw [← hf]
  funext j
  rw [← RingHom.map_mulVec,hv,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,map_ofNat]
  rfl

theorem effective_eigen (C : CMFrames F label) [IsCMField K]
    (hm : CM.Weight placeConj 1 m) :
    ∃ a : P, a ≠ 0 ∧ ∀ i, F i a = (2:P)^m (restrict K (label i)) * a := by
  obtain ⟨B,hu,hB⟩ := C K m hm
  let v := K.val ∘ cmBasis K
  let x := B *ᵥ (algebraMap k P ∘ v)
  have h (f : P →ₐ[k] ℂ) :
      f ∘ x = B.map f *ᵥ (algebraMap k ℂ ∘ v) := by
    have hv : f.toRingHom ∘ (algebraMap k P ∘ v) = algebraMap k ℂ ∘ v :=
      funext fun j => f.commutes (v j)
    show f.toRingHom ∘ (B *ᵥ (algebraMap k P ∘ v)) = _
    funext j
    rw [Function.comp_apply,RingHom.map_mulVec,hv]
    rfl
  have hx : ∃ j, x j ≠ 0 := by
    by_contra! h0
    have e : B.map P.val *ᵥ (algebraMap k ℂ ∘ v) = B.map P.val *ᵥ 0 := by
      rw [← h,mulVec_zero]
      funext j
      rw [Function.comp_apply,h0,map_zero]
      rfl
    have hz := mulVec_injective_of_isUnit hu e
    let j := (cmOrder K).symm (restrict K inclusion)
    apply (cmBasis K).ne_zero j
    apply Subtype.ext
    apply (algebraMap k ℂ).injective
    rw [show ((0:K):k) = 0 from rfl,map_zero]
    exact congrFun hz j
  obtain ⟨j,hj⟩ := hx
  refine ⟨x j,hj,fun i => ?_⟩
  have e := h (P.val.comp (F i))
  rw [hB,← mulVec_mulVec,cm_eigen hm,mulVec_smul,← h] at e
  apply Subtype.ext
  change P.val (F i (x j)) = P.val ((2:P)^m (restrict K (label i)) * x j)
  rw [map_mul,map_pow,map_ofNat]
  exact congrFun e j

theorem types (C : CMFrames F label) (T : I → Moving.Grading k P)
    (hf : ∀ i a, ((T i).H a).eval 2 = F i a) :
    ∀ K : IntermediateField ℚ k, NumberField K → IsCMField K →
      ∀ m : Places K → ℕ, CM.Weight placeConj 1 m →
        ∃ a : P, a ≠ 0 ∧ Eigen (fun i => (T i).H) a (fun i => m (restrict K (label i))) := by
  intro K hK hcm m hm
  obtain ⟨a,ha,he⟩ := C.effective_eigen hm
  exact ⟨a,ha,fun i => (T i).monomial_of_doubling (hf i) (he i)⟩

end CMFrames
end PeriodFactor.Numbers
