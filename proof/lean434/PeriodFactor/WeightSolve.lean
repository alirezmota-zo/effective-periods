import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Unitriangular equations indexed by arbitrary weights

There is one finite set of contributing indices per equation. There can
be infinitely many equations and arbitrarily many indices at each weight.
All coefficients produced by elimination stay in any common subring.
-/

namespace PeriodFactor
open Finset

variable {σ R : Type*} [Ring R]

/-- Solve simultaneously with a finite sum in each equation. -/
theorem weight_solve (w : σ → ℕ) (L : σ → Finset σ) (A : σ → σ → R)
    (hdiag : ∀ j, j ∈ L j ∧ A j j = 1)
    (lower : ∀ j i, i ∈ L j → i ≠ j → w i < w j) (b : σ → R) :
    ∃ c : σ → R, (∀ j, ∑ i ∈ L j, c i * A j i = b j) ∧
      ∀ S : Subring R, (∀ j i, i ∈ L j → A j i ∈ S) → (∀ j, b j ∈ S) → ∀ j, c j ∈ S := by
  classical
  let wf : WellFounded (fun i j : σ => w i < w j) := (measure w).wf
  let F (j : σ) (prev : ∀ i, w i < w j → R) : R :=
    b j - ∑ i ∈ (L j).erase j, (if h : w i < w j then prev i h else 0) * A j i
  let c : σ → R := wf.fix (C := fun _ => R) F
  have drop (j i : σ) (hi : i ∈ (L j).erase j) : w i < w j :=
    lower j i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  have eq (j : σ) : c j = b j - ∑ i ∈ (L j).erase j, c i * A j i := by
    refine (wf.fix_eq (C := fun _ => R) F j).trans ?_
    apply congrArg (b j - ·)
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (drop j i hi)]
  refine ⟨c, ?_, ?_⟩
  · intro j
    rw [← add_sum_erase _ _ (hdiag j).1, (hdiag j).2, mul_one, eq j, sub_add_cancel]
  · intro S hA hb j
    induction j using wf.induction with
    | h j ih =>
      rw [eq j]
      apply S.sub_mem (hb j)
      exact S.sum_mem fun i hi => S.mul_mem (ih i (drop j i hi)) (hA j i (mem_erase.mp hi).2)

/-- Any two solutions already agree by induction on the weight. -/
theorem weight_unique (w : σ → ℕ) (L : σ → Finset σ) (A : σ → σ → R)
    (hdiag : ∀ j, j ∈ L j ∧ A j j = 1)
    (lower : ∀ j i, i ∈ L j → i ≠ j → w i < w j)
    {c d : σ → R} (he : ∀ j, ∑ i ∈ L j, c i * A j i = ∑ i ∈ L j, d i * A j i) :
    c = d := by
  classical
  let wf : WellFounded (fun i j : σ => w i < w j) := (measure w).wf
  funext j
  induction j using wf.induction with
  | h j ih =>
    have et : ∑ i ∈ (L j).erase j, c i * A j i = ∑ i ∈ (L j).erase j, d i * A j i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (lower j i (mem_erase.mp hi).2 (mem_erase.mp hi).1)]
    have h := he j
    rw [← add_sum_erase _ (fun i => c i * A j i) (hdiag j).1,
      ← add_sum_erase _ (fun i => d i * A j i) (hdiag j).1, et,
      (hdiag j).2, mul_one, mul_one] at h
    exact add_right_cancel h

end PeriodFactor
