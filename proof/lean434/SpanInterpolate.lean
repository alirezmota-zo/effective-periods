import ArchAction
import SpanSamples

/-! # Recovering a Hodge cocharacter by finite interpolation

Each matrix in the Hodge cocharacter belongs to every complex subalgebra
containing the matrix at two. Integer weights, including negative ones,
are allowed. Newton interpolation acts directly on the Deligne pieces.
-/
noncomputable section
namespace PeriodFactor.Numbers.HodgeSpan
open OAI.NumberTheory.Transcendence.Groups Matrix
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

variable {n : Type} [Fintype n] [DecidableEq n]
def two := Units.mk0 (2 : ℂ) (by norm_num)

theorem distinct : Function.Injective (fun a : ℤ => (2:ℂ)^a) := by
  intro i j eq
  apply (zpow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow,Complex.ofReal_ofNat] using eq

theorem weight (M : MHS n) (z : ℂˣ) (i : ℤ × ℤ) (v : n → ℂ) (h : v ∈ M.piece i) :
    (M.mu z).val *ᵥ v = (z:ℂ)^i.1 • v := by
  have e := mem_hodgeSpace.mp (M.action_spec i h) (z,1)
  simpa only [M.mu_apply,hodgeChar_apply,Units.val_one,_root_.one_zpow,mul_one] using e

/-- The induction constructs the operator from the requested values on
the weight indices. Multiplication on the right makes the correction
term vanish on the newly added eigenspace. -/
theorem interpolation (M : MHS n) (A : Subalgebra ℂ (Matrix n n ℂ))
    (ha : (M.mu two).val ∈ A) (s : Finset ℤ) (r : ℤ → ℂ) :
    ∃ X ∈ A, ∀ i : ℤ × ℤ, i.1 ∈ s → ∀ v ∈ M.piece i, X *ᵥ v = r i.1 • v := by
  induction s using Finset.induction_on generalizing r with
  | empty => exact ⟨0,A.zero_mem,by simp⟩
  | @insert a s hs ih =>
    obtain ⟨X,hX,eq⟩ := ih (fun j => (r j-r a)/((2:ℂ)^j-2^a))
    let U := (M.mu two).val
    refine ⟨r a • (1 : Matrix n n ℂ) + X * (U - (2:ℂ)^a • (1 : Matrix n n ℂ)),
      A.add_mem (A.toSubmodule.smul_mem _ A.one_mem)
        (A.mul_mem hX (A.sub_mem ha (A.toSubmodule.smul_mem _ A.one_mem))),?_⟩
    intro i hi v hv
    have he : U *ᵥ v = (2:ℂ)^i.1 • v := weight M two i v hv
    rw [add_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,sub_mulVec,he,smul_mulVec,
      one_mulVec,← sub_smul]
    rcases Finset.mem_insert.mp hi with h|h
    · rw [h,sub_self,zero_smul,mulVec_zero,add_zero]
    · have hne : (2:ℂ)^i.1 - 2^a ≠ 0 := sub_ne_zero.mpr
        (distinct.ne (show i.1 ≠ a from fun e => hs (e ▸ h)))
      rw [mulVec_smul,eq i h v hv,smul_smul,mul_div_cancel₀ _ hne,
        ← add_smul,add_sub_cancel]

theorem mu_mem (M : MHS n) (A : Subalgebra ℂ (Matrix n n ℂ))
    (ha : (M.mu two).val ∈ A) (t : ℂˣ) : (M.mu t).val ∈ A := by
  classical
  let s := M.finite_piece.toFinset.image Prod.fst
  obtain ⟨X,hX,eX⟩ := interpolation M A ha s (fun j => (t:ℂ)^j)
  suffices (M.mu t).val = X by rwa [this]
  apply Matrix.toLinAlgEquiv'.injective
  apply M.internal.ext_linear
  intro i v hv
  rw [toLinAlgEquiv'_apply,toLinAlgEquiv'_apply,weight M t i v hv]
  by_cases hi : M.piece i = ⊥
  · rw [hi,Submodule.mem_bot] at hv
    simp [hv]
  exact (eX i (Finset.mem_image.mpr ⟨i,Set.Finite.mem_toFinset _ |>.mpr hi,rfl⟩) v hv).symm

#print axioms mu_mem
end PeriodFactor.Numbers.HodgeSpan
