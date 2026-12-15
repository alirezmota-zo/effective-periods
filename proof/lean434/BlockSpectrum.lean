import BlockCharacters
import BlockPair
import CMLeft

/-! # Recovering the CM classification from finite polarized blocks -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion Matrix Galois Moving
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {I : Type} {dir : Γ → I} {label : I → Γ}

/-- Comparison with the original polarized operators only up to
conjugation inside the finite group. -/
structure BlockGeometry (B : Block I) (dir : Γ → I) (label : I → Γ) where
  spans : B.Spans
  polar : BlockPolar B.G
  same : ∀ i, ∃ y ∈ B.G, B.g i = y * B.g (dir (label i)) * y⁻¹
  local_dir : ∃ s : Finset k, ∀ γ δ : Γ, (∀ z ∈ s, γ z = δ z) →
    B.g (dir γ) = B.g (dir δ)
  recover : ∀ i : polar.H, ∃ y ∈ B.G,
    polar.U i = y * B.g (dir (embed ((polar.restrict i)⁻¹))) * y⁻¹

namespace Blocks
variable (A : Blocks I)

theorem reads (j : A.J) (e : (A.R j).Index) (n : I → ℕ)
    (he : ∀ i, A.F i (flat (A.R j).B e) = (2:P)^n i * flat (A.R j).B e) :
    (A.R j).Reads e n := by
  let a := flat (A.R j).B e
  have hm (l : List I) : act2 A.F l a = (2:P)^(l.map n).sum * a := by
    induction l with
    | nil => simp [act2]
    | cons i l ih =>
      change A.F i (act2 A.F l a) = _
      rw [ih,map_mul,map_pow,map_ofNat,show A.F i a = (2:P)^n i * a from he i,
        List.map_cons,List.sum_cons,pow_add]
      ring
  intro l
  rw [Block.read,← A.product]
  have h := congrArg P.val (hm l)
  rw [map_mul,map_pow,map_ofNat] at h
  exact h

theorem spectrum (D : ∀ j, BlockGeometry (A.R j) dir label) :
    SpectrumTest A.F dir label := by
  intro a ha n he
  obtain ⟨j,e,rfl⟩ := A.capture a
  have h := A.reads j e n he
  have ne : flat ((A.R j).B.map P.val) e ≠ 0 := fun hz => ha (Subtype.ext hz)
  have compare (i k' : I) (hc : ∃ y ∈ (A.R j).G,
      (A.R j).g i = y * (A.R j).g k' * y⁻¹) : n i = n k' := by
    have t := h.conjugate (D j).spans k' _ hc 1 (A.R j).G.one_mem
    rw [Units.val_mul,h.right (D j).spans i _ (A.R j).G.one_mem] at t
    have nz : (A.R j).read e (1 : (Matrix (A.R j).ι (A.R j).ι ℂ)ˣ).val ≠ 0 := by
      rw [Block.read,Units.val_one,one_mul]
      exact ne
    apply Nat.pow_right_injective (a := 2) (by decide)
    apply Nat.cast_injective (R := ℂ)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using mul_right_cancel₀ nz t
  refine ⟨funext (fun i => compare i _ ((D j).same i)),?_,?_⟩
  · obtain ⟨s,hs⟩ := (D j).local_dir
    refine ⟨s,fun γ δ hγ => compare (dir γ) (dir δ) ⟨1,(A.R j).G.one_mem,?_⟩⟩
    simpa using hs γ δ hγ
  · apply (D j).polar.paired ne
    intro i g hg
    exact h.conjugate (D j).spans _ _ ((D j).recover i) g hg

def polarized (hd : ∀ γ, label (dir γ) = γ) (D : ∀ j, BlockGeometry (A.R j) dir label)
    (C : CMLeft A.F label) : PairedSpectrum A.F :=
  ⟨dir,label,hd,A.spectrum D,A.orbit (fun j => (D j).spans),C.frames⟩

end Blocks
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.Blocks.spectrum
#print axioms PeriodFactor.Numbers.Blocks.polarized
