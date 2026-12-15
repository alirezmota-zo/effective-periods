import SpanSwap
import SpanClosure
import BlockSpectrum

/-! # Positive doubling words span the full finite Hodge group

Recover the two Hodge coordinates in the matrix algebra of positive words.
Interpolation gives the first coordinate and the first-weight projectors.
On a given first weight the opposite Hodge action is the corresponding
diagonal block of the conjugate first action, since all error terms lower
the first weight. The rational closed subgroup argument then applies to
the full two-parameter action defining the Mumford–Tate group.
-/
noncomputable section
namespace PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence.Groups Matrix
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

namespace HodgeSpan
open DirectSum
variable {n : Type} [Fintype n] [DecidableEq n]

/-- A family of first-weight projectors acting on all Deligne pieces. -/
theorem projectors (M : MHS n) (A : Subalgebra ℂ (Matrix n n ℂ))
    (ha : (M.mu two).val ∈ A) :
    ∃ P : ℤ → Matrix n n ℂ, (∀ a, P a ∈ A) ∧
      ∀ a i, ∀ v ∈ M.piece i, P a *ᵥ v = if i.1 = a then v else 0 := by
  classical
  let s := M.finite_piece.toFinset.image Prod.fst
  choose P hp he using fun a : ℤ => interpolation M A ha s
    (fun j => if j = a then (1:ℂ) else 0)
  refine ⟨P,hp,?_⟩
  intro a i v hv
  by_cases hi : M.piece i = ⊥
  · rw [hi,Submodule.mem_bot] at hv
    simp [hv]
  rw [he a i (Finset.mem_image.mpr ⟨i,Set.Finite.mem_toFinset _ |>.mpr hi,rfl⟩) v hv]
  split <;> simp

/-- Extract the weight-diagonal part of the conjugate first cocharacter. -/
theorem opposite_mem (M : MHS n) (A : Subalgebra ℂ (Matrix n n ℂ))
    (ha : (M.mu two).val ∈ A) (t : ℂˣ)
    (hc : (twist cc (M.mu (twist cc t))).val ∈ A) :
    (M.action (1,t)).val ∈ A := by
  classical
  let s := M.finite_piece.toFinset.image Prod.fst
  obtain ⟨P,hp,he⟩ := projectors M A ha
  let Y := (twist cc (M.mu (twist cc t))).val
  have kill (a b : ℤ) (v) (hv : v ∈ lower M a b) : P a *ᵥ v = 0 := by
    refine part_induction (motive := fun w => P a *ᵥ w = 0) hv ?_ ?_ ?_
    · intro i hi w hw
      rw [he a i w hw,if_neg hi.1.ne]
    · simp
    · intro x y hx hy
      rw [mulVec_add,hx,hy,add_zero]
  suffices e : (M.action (1,t)).val = ∑ a ∈ s, P a * Y * P a by
    rw [e]
    exact A.sum_mem fun a _ => A.mul_mem (A.mul_mem (hp a) hc) (hp a)
  apply Matrix.toLinAlgEquiv'.injective
  apply M.internal.ext_linear
  intro i v hv
  rw [toLinAlgEquiv'_apply,toLinAlgEquiv'_apply]
  by_cases hi : M.piece i = ⊥
  · rw [hi,Submodule.mem_bot] at hv
    simp [hv]
  have hmem : i.1 ∈ s := Finset.mem_image.mpr ⟨i,Set.Finite.mem_toFinset _ |>.mpr hi,rfl⟩
  rw [Matrix.sum_mulVec,Finset.sum_eq_single_of_mem i.1 hmem]
  · have e : P i.1 *ᵥ (Y *ᵥ v - (t:ℂ)^i.2 • v) = 0 :=
      kill _ _ _ (residual_lower t hv)
    rw [mulVec_sub,mulVec_smul,he _ _ _ hv,if_pos rfl,sub_eq_zero] at e
    rw [← mulVec_mulVec,he _ _ _ hv,if_pos rfl,← mulVec_mulVec,e]
    simpa only [hodgeChar_apply,Units.val_one,_root_.one_zpow,one_mul] using
      mem_hodgeSpace.mp (M.action_spec i hv) (1,t)
  · intro a _ hne
    rw [← mulVec_mulVec,he _ _ _ hv,if_neg hne.symm,mulVec_zero]

theorem action_mem (M : MHS n) (A : Subalgebra ℂ (Matrix n n ℂ))
    (ha : (M.mu two).val ∈ core A) (t : HT) : (M.action t).val ∈ core A := by
  have h : t = (t.1,1) * (1,t.2) := by simp
  rw [h,map_mul,Units.val_mul]
  exact (core A).mul_mem (mu_mem M _ ha _) (opposite_mem M _ ha _
    (core_twist A (mu_mem M _ ha _) cc))

/-- A single real parameter and its field twists suffice for the complete
Mumford–Tate group, without a separate cocharacter generation hypothesis. -/
theorem mt_mem (M : MHS n) (A : Subalgebra ℂ (Matrix n n ℂ))
    (ha : ∀ σ : GalC, (twist σ (M.mu two)).val ∈ A) {x} (hx : x ∈ M.mt) :
    x.val ∈ A :=
  from_closure M.action A (action_mem M A ha) hx

#print axioms mt_mem
end HodgeSpan

namespace Block
open HodgeSpan
variable {I : Type} (B : Block I)

/-- The comparison and the sampled arithmetic conjugates recover the
twisted first operators. This suffices for the complete span condition. -/
theorem spans_of_hodge (M : MHS B.ι) (gen : B.G ≤ M.mt)
    (recover : ∀ σ : GalC, ∃ i : I,
      (∃ y ∈ B.G, twist σ (M.mu two) = y * B.g i * y⁻¹) ∧ B.Samples i) :
    B.Spans := by
  intro x hx
  refine mt_mem M B.wordAlg ?_ (gen hx)
  intro σ
  obtain ⟨i,⟨y,hy,e⟩,hs⟩ := recover σ
  rw [e]
  exact B.conjugate_mem hs hy

theorem spans_of_system {K : IntermediateField ℚ ℂ} {J : Type*} (X : RSys K J B.ι)
    (h : HT → J) (hm : X.IsMHS h) (gen : B.G ≤ X.mt h)
    (recover : ∀ σ : GalC, ∃ i : I,
      (∃ y ∈ B.G, twist σ (X.T (h (two,1))) = y * B.g i * y⁻¹) ∧ B.Samples i) :
    B.Spans := by
  obtain ⟨M,hM⟩ := hm
  apply B.spans_of_hodge M (gen.trans hM.mt_eq.le)
  simpa only [hM.act,M.mu_apply] using recover

#print axioms spans_of_hodge
#print axioms spans_of_system
end Block
end PeriodFactor.Numbers
