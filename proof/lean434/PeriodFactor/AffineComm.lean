import PeriodFactor.Ideal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Translations from the affine group in dimension one

If all elements commute, every nonidentity element cuts out an affine line
containing all the parameter pairs. In the absence of such a relation, a
nontrivial commutator supplies a translation over the original field.
-/

namespace PeriodFactor.FiniteMotion
variable {k : Type*} [Field k]

def affine (a b : k) : Matrix (Fin 2) (Fin 2) k := !![a,0;b,1]

theorem translation (H : Subgroup (Matrix (Fin 2) (Fin 2) k)ˣ)
    (hr : ∀ a b c : k, (∀ M ∈ H, a * M.val 0 0 + b * M.val 1 0 + c = 0) →
      a = 0 ∧ b = 0 ∧ c = 0)
    (hf : ∀ M ∈ H, M.val = affine (M.val 0 0) (M.val 1 0)) :
    ∃ M ∈ H, ∃ d : k, d ≠ 0 ∧ M.val = affine 1 d := by
  have top (M) (hM : M ∈ H) (N : (Matrix (Fin 2) (Fin 2) k)ˣ) :
      (M * N).val 0 0 = M.val 0 0 * N.val 0 0 := by
    have hm : M.val 0 1 = 0 := by rw [hf M hM]; rfl
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,hm,zero_mul,add_zero]
  have bot (M) (hM : M ∈ H) (N : (Matrix (Fin 2) (Fin 2) k)ˣ) :
      (M * N).val 1 0 = M.val 1 0 * N.val 0 0 + N.val 1 0 := by
    have hm : M.val 1 1 = 1 := by rw [hf M hM]; rfl
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,hm,one_mul]
  obtain ⟨M,hM,N,hN,hne⟩ : ∃ M ∈ H, ∃ N ∈ H, M * N ≠ N * M := by
    by_contra! h
    suffices hz : ∀ M ∈ H, M.val 1 0 = 0 by
      exact one_ne_zero (hr 0 1 0 (fun M hm => by simp [hz M hm])).2.1
    intro M hm
    refine (hr (M.val 1 0) (1 - M.val 0 0) (-M.val 1 0) ?_).1
    intro N hn
    have e := (bot M hm N).symm.trans ((congrArg (fun R => R.val 1 0)
      (h M hm N hn)).trans (bot N hn M))
    calc
      _ = (M.val 1 0 * N.val 0 0 + N.val 1 0) -
          (N.val 1 0 * M.val 0 0 + M.val 1 0) := by ring
      _ = 0 := sub_eq_zero.mpr e
  let R := (M * N) * (N * M)⁻¹
  have hR : R ∈ H := H.mul_mem (H.mul_mem hM hN) (H.inv_mem (H.mul_mem hN hM))
  have h1 : R.val 0 0 = 1 := by
    unfold R
    rw [top _ (H.mul_mem hM hN),top M hM,mul_comm (M.val 0 0),
        ← top N hN,← top _ (H.mul_mem hN hM),mul_inv_cancel]
    rfl
  refine ⟨R,hR,R.val 1 0,?_,(hf R hR).trans (by rw [h1])⟩
  intro hz
  apply hne
  apply mul_inv_eq_one.mp
  change R = 1
  apply Units.ext
  rw [hf R hR,h1,hz,Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end PeriodFactor.FiniteMotion
