import PeriodFactor.OrbitPolarized
import PeriodFactor.RightMatrix

/-! # Pairing on a finite matrix block

A single observed entry detects a nonzero column modulo the subspace
annihilated by all translates of its row. Polarization on this quotient
gives the paired sums, with the order reversed under inverse restriction.
-/

noncomputable section
namespace PeriodFactor.Numbers
open OrbitDegree Galois FiniteMotion Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure BlockPolar (G : Subgroup (Matrix ι ι ℂ)ˣ) where
  H : Type
  [groupH : Group H]
  restrict : H →* AutK
  onto : Function.Surjective restrict
  c : H
  conj : restrict c = conjK
  U : H → (Matrix ι ι ℂ)ˣ
  mem : ∀ i, U i ∈ G
  layers : PolarizedLayers c (fun i => Matrix.toLin' (U i).val)

attribute [instance] BlockPolar.groupH

namespace BlockPolar
variable {G : Subgroup (Matrix ι ι ℂ)ˣ} (P : BlockPolar G)
    {n : Γ → ℕ} {B : Matrix ι ι ℂ} {e : ι × ι}

theorem paired (hne : flat B e ≠ 0)
    (h : ∀ i (g : (Matrix ι ι ℂ)ˣ), g ∈ G →
      flat ((g * P.U i).val * B) e = (2:ℂ)^n (embed ((P.restrict i)⁻¹)) *
        flat (g.val * B) e) : AllPairs n := by
  let x : ι → ℂ := fun j => B j e.2
  let N : Submodule ℂ (ι → ℂ) :=
    { carrier := {v | ∀ g : (Matrix ι ι ℂ)ˣ, g ∈ G → (g.val *ᵥ v) e.1 = 0}
      zero_mem' := fun g _ => by rw [mulVec_zero]; rfl
      add_mem' := fun {v w} hv hw g hg => by
        rw [mulVec_add, Pi.add_apply, hv g hg, hw g hg, zero_add]
      smul_mem' := fun r v hv g hg => by
        rw [mulVec_smul, Pi.smul_apply, hv g hg, smul_zero] }
  have st (i : P.H) (v : ι → ℂ) (hv : v ∈ N) : Matrix.toLin' (P.U i).val v ∈ N := by
    intro g hg
    change (g.val *ᵥ ((P.U i).val *ᵥ v)) e.1 = 0
    rw [mulVec_mulVec]
    exact hv (g * P.U i) (G.mul_mem hg (P.mem i))
  have hx : x ∉ N := by
    intro hz
    have h0 := hz 1 G.one_mem
    rw [Units.val_one, one_mulVec] at h0
    exact hne h0
  let w (i : P.H) := n (embed ((P.restrict i)⁻¹))
  have ev (i : P.H) : Matrix.toLin' (P.U i).val x - (2:ℂ)^w i • x ∈ N := by
    intro g hg
    change (g.val *ᵥ ((P.U i).val *ᵥ x - (2:ℂ)^w i • x)) e.1 = 0
    rw [mulVec_sub, mulVec_mulVec, mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_eq_zero]
    exact h i g hg
  obtain ⟨r, hr⟩ := P.layers.sums N st hx (n := w) ev
  have hc : conjK⁻¹ = conjK := by
    apply inv_eq_iff_mul_eq_one.mpr
    apply AlgEquiv.ext
    intro z
    exact Subtype.ext (Complex.conj_conj _)
  intro g
  obtain ⟨u, hu⟩ := P.onto g⁻¹
  refine ⟨w (1*u) + w (1*P.c*u), fun l => ?_⟩
  obtain ⟨v, hv⟩ := P.onto l⁻¹
  have eq : w (v*u) + w (v*P.c*u) = w (1*u) + w (1*P.c*u) := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    apply Nat.cast_injective (R := ℂ)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hr v u).trans (hr 1 u).symm
  conv_lhs at eq =>
    simp only [w, map_mul, hv, hu, P.conj, _root_.mul_inv_rev, inv_inv, hc, ← mul_assoc]
  exact eq

end BlockPolar
end PeriodFactor.Numbers
