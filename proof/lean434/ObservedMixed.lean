import SystemScale
import MixedOrbit
import CMLeft

/-! # Numerical row tests stated directly on finite comparisons -/
noncomputable section
namespace PeriodFactor.Numbers
open Matrix FiniteMotion NumericalBridge.EulerGap Galois OrbitRead NumberField
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 260000

variable {I : Type} {A : Blocks I} {base : I} {label : I → Γ}

def ObservedMixed (A : Blocks I) (base : I) : Prop :=
  ∀ big s (J : Type) [Fintype J] (x : J → P), (∀ a, (x a:ℂ) ∈ raw big s) →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (N : Matrix ι ι ℂ)
        (w : ι → ℕ) (o j : J → ι),
      Shape w N ∧ Below (lowerWeights {(tau:ℂ)} (raw big) s) w (s+1) N ∧
      (∀ a, w (o a) = 0) ∧ (∀ a, w (j a) = s+1) ∧
      (∀ a, N (o a) (j a) = (x a:ℂ)) ∧ (∀ a l, N (o a) l ∈ baseAlg big) ∧
      Nonempty (Observed A base w (MixedOrbit.D w * N))

theorem ObservedMixed.mixed (M : ObservedMixed A base) : MixedOrbit A.F base := by
  intro big s J _ x hx
  obtain ⟨ι,fi,di,N,w,o,j,sh,sm,ho,hj,hv,inside,⟨O⟩⟩ := M big s J x hx
  have val (a l) : P.val (O.entry (o a) l) = N (o a) l := by
    rw [O.value,MixedOrbit.D,diagonal_mul,ho,pow_zero,one_mul]
  refine ⟨⟨ι,N,w,o,j,fun a => O.entry (o a),O.q,O.v,sh,sm,ho,hj,?_,val,?_,
    O.qv,O.vq,O.qb,O.vb,?_,O.X.group,O.orbit,O.scale _ tau_cne,O.lift⟩⟩
  · intro a
    exact Subtype.ext ((val a _).trans (hv a))
  · intro a l
    change P.val (O.entry (o a) l) ∈ baseAlg big
    rw [val]
    exact inside _ _
  · exact fun a => O.row (o a) _ (O.value _)

def CMComparisons (A : Blocks I) (label : I → Γ) : Prop :=
  ∀ K : IntermediateField ℚ k, NumberField K → IsCMField K →
    ∀ m : Places K → ℕ, CM.Weight placeConj 1 m →
    ∃ (j : A.J) (b : (A.R j).ι → K) (J D : Matrix (A.R j).ι (A.R j).ι ℂ),
      b ≠ 0 ∧ (∀ x : Places K, J *ᵥ (x ∘ b) = cmSign m x • (x ∘ b)) ∧
      Dᵀ * rotate J (2:ℂ)⁻¹ = 1 ∧
      ∀ i, ((A.R j).g i).val = D.map (cmLift (label i))

theorem CMComparisons.left (C : CMComparisons A label) : CMLeft A.F label := by
  intro K hk hc m hm
  obtain ⟨j,b,J,D,hb,hp,hd,he⟩ := C K hk hc m hm
  refine ⟨⟨(A.R j).ι,(A.R j).B,(A.R j).orbit.unit,b,hb,J,hp,D,hd,?_⟩⟩
  intro i
  refine ⟨1,(twistAlgebra D).one_mem,?_⟩
  rw [Units.val_one,one_mul,inv_one,Units.val_one,mul_one,← he]
  exact (A.joint j).left i
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.ObservedMixed.mixed
#print axioms PeriodFactor.Numbers.CMComparisons.left
