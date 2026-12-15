import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Ring

/-!
# A conjugated weight operator determines successive matrix entries

The weights may repeat. Both the inverse and the error in the leading
term of the conjugation are controlled by strictly smaller positive gaps.
No choice of order inside a weight block enters the argument.
-/

namespace PeriodFactor.Moving
open Finset

variable {ι A k : Type*} [CommRing A] [Field k] [Algebra k A]

/-- An entry away from the diagonal can be nonzero only at a strictly
increasing pair of weights. -/
def Upper (w : ι → ℕ) (M : Matrix ι ι A) : Prop :=
  ∀ i j, i ≠ j → w j ≤ w i → M i j = 0

variable [Fintype ι] {w : ι → ℕ} {B C W R T : Matrix ι ι A}

namespace Upper

theorem mul (hR : Upper w R) (hT : Upper w T) : Upper w (R*T) := by
  intro i j hne hle
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h : i = l
  · subst l
    rw [hT i j hne hle,mul_zero]
  by_cases h' : l = j
  · subst l
    rw [hR i j hne hle,zero_mul]
  rcases le_total (w l) (w i) with hl|hl
  · rw [hR i l h hl,zero_mul]
  · rw [hT l j h' (hle.trans hl),mul_zero]

theorem diag (hR : Upper w R) (hT : Upper w T) (i : ι) :
    (R*T) i i = R i i * T i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro l _ hl
    rcases le_total (w l) (w i) with h|h
    · rw [hR i l (Ne.symm hl) h,zero_mul]
    · rw [hT l i hl h,mul_zero]
  · simp

/-- Extract the two endpoints of a positive gap. -/
theorem endpoints (hR : Upper w R) (hT : Upper w T) (S : Subalgebra k A)
    {i j : ι} (h : w i < w j)
    (hm : ∀ l, w i < w l → w l < w j → R i l * T l j ∈ S) :
    (R*T) i j - R i i * T i j - R i j * T j j ∈ S := by
  classical
  have hne : j ≠ i := by intro he; subst j; exact Nat.lt_irrefl _ h
  have hj : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hne,mem_univ _⟩
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left,
    ← add_sum_erase _ _ hj,add_sub_cancel_left]
  refine S.sum_mem fun l hl => ?_
  obtain ⟨hlj,hi⟩ := mem_erase.mp hl
  have hli := (mem_erase.mp hi).1
  rcases lt_or_ge (w i) (w l) with hil|hil
  · rcases lt_or_ge (w l) (w j) with hlj'|hlj'
    · exact hm l hil hlj'
    · rw [hT l j hlj hlj',mul_zero]
      exact S.zero_mem
  · rw [hR i l (Ne.symm hli) hil,zero_mul]
    exact S.zero_mem

end Upper

variable [DecidableEq ι]

/-- Even the block structure of the inverse follows from the one-sided equation. -/
theorem inverse_shape (hB : Upper w B) (b : ∀ i, B i i = 1) (hc : C*B = 1) :
    Upper w C ∧ ∀ i, C i i = 1 := by
  have aux (i j : ι) (h : w j ≤ w i) : C i j = if i = j then 1 else 0 := by
    induction j using (measure w).wf.induction with
    | h j ih =>
      have he := congrArg (fun M : Matrix ι ι A => M i j) hc
      change (C*B) i j = (1 : Matrix ι ι A) i j at he
      rw [Matrix.mul_apply,Matrix.one_apply,Finset.sum_eq_single j,b,mul_one] at he
      · exact he
      · intro l _ hn
        rcases lt_or_ge (w l) (w j) with hl|hl
        · have hne : i ≠ l := by intro e; subst l; omega
          rw [ih l hl (hl.le.trans h),if_neg hne,zero_mul]
        · rw [hB l j hn hl,mul_zero]
      · simp
  exact ⟨fun i j he h => (aux i j h).trans (if_neg he),
    fun i => (aux i i le_rfl).trans (if_pos rfl)⟩

/-- On a fixed range of gaps the inverse uses no new scalars. -/
theorem inverse_mem (S : Subalgebra k A) (hB : Upper w B)
    (b : ∀ i, B i i = 1) (hc : C*B = 1) (n : ℕ)
    (small : ∀ u v, w u < w v → w v - w u < n → B u v ∈ S)
    (i j : ι) (h : w i < w j) (hn : w j - w i < n) : C i j ∈ S := by
  obtain ⟨hC,c⟩ := inverse_shape hB b hc
  induction j using (measure w).wf.induction with
  | h j ih =>
    have hm := hC.endpoints hB S h (fun l hl hl' =>
      S.mul_mem (ih l hl' hl (by omega)) (small l j hl' (by omega)))
    have hne : i ≠ j := by intro he; subst j; omega
    rw [hc,Matrix.one_apply,if_neg hne,c,b,one_mul,mul_one] at hm
    have e := S.sub_mem (S.sub_mem S.zero_mem (small i j h hn)) hm
    rwa [sub_sub_cancel] at e

theorem conjugate_block (hB : Upper w B) (b : ∀ i, B i i = 1) (hc : C*B = 1)
    (hW : Upper w W) (d : ∀ i, W i i = (w i : A))
    (i j : ι) (h : w j ≤ w i) :
    (C*W*B) i j = if i = j then (w i : A) else 0 := by
  obtain ⟨hC,c⟩ := inverse_shape hB b hc
  split
  · subst j
    rw [(hC.mul hW).diag hB,hC.diag hW,c,d,b,one_mul,mul_one]
  · exact ((hC.mul hW).mul hB) i j ‹i ≠ j› h

/-- Entry formula with no hypothesis on the inverse other than C * B = 1.
The coefficients of W can lie in the chosen subalgebra itself. -/
theorem conjugate_entry (S : Subalgebra k A) (hB : Upper w B) (b : ∀ i, B i i = 1)
    (hc : C*B = 1) (hW : Upper w W) (d : ∀ i, W i i = (w i : A))
    (hw : ∀ u v, W u v ∈ S) {i j : ι} (h : w i < w j)
    (small : ∀ u v, w u < w v → w v - w u < w j - w i → B u v ∈ S) :
    (C*W*B) i j - ((w i : A) - (w j : A)) * B i j ∈ S := by
  obtain ⟨hC,c⟩ := inverse_shape hB b hc
  have hl := inverse_mem S hB b hc (w j - w i) small
  have cb := hC.endpoints hB S h (fun l hl₁ hl₂ =>
    S.mul_mem (hl i l hl₁ (by omega)) (small l j hl₂ (by omega)))
  have hne : i ≠ j := by intro e; subst j; omega
  rw [hc,Matrix.one_apply,if_neg hne,c,b,one_mul,mul_one] at cb
  have cw := hC.endpoints hW S h (fun l hl₁ hl₂ =>
    S.mul_mem (hl i l hl₁ (by omega)) (hw l j))
  rw [c,d,one_mul] at cw
  have mid (l : ι) (hil : w i < w l) (hlj : w l < w j) : (C*W) i l ∈ S := by
    have e := hC.endpoints hW S hil (fun t ht _ =>
      S.mul_mem (hl i t ht (by omega)) (hw t l))
    rw [c,one_mul] at e
    have m := S.add_mem (S.add_mem e (S.mul_mem (hl i l hil (by omega)) (hw l l))) (hw i l)
    rwa [sub_add_cancel,sub_add_cancel] at m
  have cwb := (hC.mul hW).endpoints hB S h (fun l hil hlj =>
    S.mul_mem (mid l hil hlj) (small l j hlj (by omega)))
  rw [hC.diag hW,c,d,b,one_mul,mul_one] at cwb
  have m := S.sub_mem (S.add_mem (S.add_mem cwb cw) (hw i j)) (S.mul_mem cb (S.natCast_mem (w j)))
  convert m using 1
  ring

/-- The change between entries is triangular in both directions over
a field of characteristic zero. This holds for each cutoff, even if one
knows nothing about the entries at or above the cutoff. -/
theorem conjugate_layers [CharZero k] (S : Subalgebra k A) (hB : Upper w B)
    (b : ∀ i, B i i = 1) (hc : C*B = 1) (hW : Upper w W) (d : ∀ i, W i i = (w i : A))
    (hw : ∀ u v, W u v ∈ S) (n : ℕ) :
    (∀ i j, w i < w j → w j - w i < n → (C*W*B) i j ∈ S) ↔
    (∀ i j, w i < w j → w j - w i < n → B i j ∈ S) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro e i j h hn
      have hs := (ih (w j - w i) hn).mp (fun u v huv hlt => e u v huv (hlt.trans hn))
      have hx := S.sub_mem (e i j h hn) (conjugate_entry S hB b hc hW d hw h hs)
      rw [sub_sub_cancel] at hx
      let z : k := (w i : k) - (w j : k)
      have hz : z ≠ 0 := sub_ne_zero.mpr (fun he => h.ne (Nat.cast_injective (R := k) he))
      have em : z • B i j ∈ S := by
        rw [Algebra.smul_def]
        simpa only [z,map_sub,map_natCast] using hx
      have hu := S.toSubmodule.smul_mem z⁻¹ em
      rwa [inv_smul_smul₀ hz] at hu
    · intro e i j h hn
      have hx := conjugate_entry S hB b hc hW d hw h (fun u v huv hlt => e u v huv (hlt.trans hn))
      have m := S.add_mem hx (S.mul_mem (S.sub_mem (S.natCast_mem (w i)) (S.natCast_mem (w j))) (e i j h hn))
      rwa [sub_add_cancel] at m

/-- Scalar coefficient version of the conjugation formula. -/
theorem conjugate_scalar_entry (S : Subalgebra k A) (hB : Upper w B)
    (b : ∀ i, B i i = 1) (hc : C*B = 1) (hW : Upper w W) (d : ∀ i, W i i = (w i : A))
    (hw : ∀ u v, ∃ z : k, W u v = algebraMap k A z) {i j : ι} (h : w i < w j)
    (small : ∀ u v, w u < w v → w v - w u < w j - w i → B u v ∈ S) :
    (C*W*B) i j - ((w i : A) - (w j : A)) * B i j ∈ S := by
  refine conjugate_entry S hB b hc hW d ?_ h small
  intro u v
  obtain ⟨z,hz⟩ := hw u v
  rw [hz]
  exact S.algebraMap_mem z

end PeriodFactor.Moving
