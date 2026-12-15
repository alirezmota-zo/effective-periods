import DualFrames

/-! # Effectivity from an explicit comparison in graded coordinates

The first index of a nonzero Hodge piece is one of the specified
nonnegative weights. This calculation needs only the action at two.
-/
noncomputable section
namespace NumericalBridge.Graded
open PeriodFactor.Numbers Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} {B : Matrix ι ι ℂ}
    {p : RSys.Pred qbar HT} (D : Graded p w B)

theorem exists_weight (i : ℤ × ℤ) (hi : D.X.hodgePiece id i ≠ ⊥) :
    ∃ j, i.1 = (w j : ℤ) := by
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hi
  let y := D.X.P.val *ᵥ v
  have e : B *ᵥ y = v := by
    rw [← D.comparison,show y = D.X.P.val *ᵥ v from rfl,mulVec_mulVec,Units.inv_mul,one_mulVec]
  have hval : (D.X.T (HodgeSpan.two,1)).val *ᵥ v = (2:ℂ)^i.1 • v := by
    simpa only [id_eq,hodgeChar_apply,Units.val_one,_root_.one_zpow,mul_one] using!
      RSys.mem_hodgePiece.mp hv (HodgeSpan.two,1)
  have hd : (diagonal (fun j => (2:ℂ)^w j)) *ᵥ y = (2:ℂ)^i.1 • y := by
    have aux : B *ᵥ ((diagonal (fun j => (HodgeSpan.two:ℂ)^w j)) *ᵥ y) =
        B *ᵥ ((2:ℂ)^i.1 • y) := by
      rw [mulVec_mulVec,← D.action,← mulVec_mulVec,e,hval,mulVec_smul,e]
    have z := congrArg (D.X.P.val *ᵥ ·) aux
    simpa only [← D.comparison,mulVec_mulVec,← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul,one_mulVec] using! z
  have hn : y ≠ 0 := fun h => hne (by rw [← e,h,mulVec_zero])
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have he := congrFun hd j
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at he
  refine ⟨j,HodgeSpan.distinct ?_⟩
  change (2:ℂ)^i.1 = (2:ℂ)^(w j : ℤ)
  rw [zpow_natCast]
  exact (mul_right_cancel₀ (show y j ≠ 0 from hj) he).symm

theorem nonneg : ∀ i, D.X.hodgePiece id i ≠ ⊥ → 0 ≤ i.1 := by
  intro i hi
  obtain ⟨j,h⟩ := D.exists_weight i hi
  rw [h]
  exact Int.natCast_nonneg _

theorem stage (cl : p.TensorClosed)
    (comp : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] (Z : RSys qbar HT a),
      p Z → Z.ArchComparison) : Arch.Stage D.X :=
  Arch.Stage.of_comparison cl comp D.mem D.nonneg

#print axioms exists_weight
#print axioms nonneg
#print axioms stage
end NumericalBridge.Graded
