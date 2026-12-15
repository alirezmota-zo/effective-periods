import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import PeriodFactor.ScalarActions

/-!
# Coefficient descent from evaluation on scalars

A polynomial whose values lie in a linear subspace on more distinct scalars
than its degree has all its coefficients in that subspace. The subspace can
have infinite dimension and infinite codimension. In the numerical comparison
only one grading needs this test, and the test sets may depend on the period.
-/

noncomputable section
namespace PeriodFactor
open Polynomial
section
variable {k D : Type*} [Field k] [CommRing D] [Algebra k D]

/-- Finite interpolation with values in an arbitrary k-linear subspace. -/
theorem coeff_mem_of_many_eval_mem (p : Polynomial D) (V : Submodule k D)
    {s : Finset k} (hs : p.natDegree < s.card)
    (h : ∀ x ∈ s, p.eval (algebraMap k D x) ∈ V) (n : ℕ) : p.coeff n ∈ V := by
  classical
  by_contra hn
  obtain ⟨f, hf, hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let q : Polynomial k := ∑ i ∈ p.support, monomial i (f (p.coeff i))
  have hq (m : ℕ) : q.coeff m = f (p.coeff m) := by
    dsimp [q]
    rw [finset_sum_coeff, Finset.sum_eq_single m]
    · rw [coeff_monomial, if_pos rfl]
    · intro i _ hi
      rw [coeff_monomial, if_neg hi]
    · intro hm
      rw [coeff_monomial, notMem_support_iff.mp hm, map_zero, if_pos rfl]
  have hd : q.natDegree ≤ p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [hq, coeff_eq_zero_of_natDegree_lt hm, map_zero]
  have he (x : k) : q.eval x = f (p.eval (algebraMap k D x)) := by
    dsimp [q]
    rw [eval_finset_sum, eval_eq_sum, Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, mul_comm (p.coeff i), ← map_pow, ← Algebra.smul_def,
      map_smul, smul_eq_mul, mul_comm]
  have hz : q = 0 := by
    refine q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun x : s => (x : k)) Subtype.val_injective ?_ ?_
    · intro x
      rw [he, ← Submodule.mem_bot k, ← hv]
      exact ⟨_, h x x.property, rfl⟩
    · rw [Fintype.card_coe]
      exact hd.trans_lt hs
  exact hf (by rw [← hq, hz, coeff_zero])

/-- Infinitely many evaluations suffice, without an explicit degree bound. -/
theorem coeff_mem_of_eval_mem (p : Polynomial D) (V : Submodule k D)
    {s : Set k} (hs : s.Infinite) (h : ∀ x ∈ s, p.eval (algebraMap k D x) ∈ V)
    (n : ℕ) : p.coeff n ∈ V := by
  obtain ⟨t, ht, hcard⟩ := hs.exists_subset_card_eq (p.natDegree + 1)
  exact coeff_mem_of_many_eval_mem p V (s := t) (by rw [hcard]; exact Nat.lt_succ_self _)
    (fun x hx => h x (ht hx)) n

end

namespace Numbers
open scoped TensorProduct
open Galois (Γ)

variable {Ω D I : Type} [CommRing Ω] [Algebra k Ω]
    [Field D] [Algebra k D]

/-- The coefficient condition follows from the specialization condition. -/
theorem coefficients_of_evaluations (F : CM.Torus k D I Γ tau)
    (e : Ω ⊗[k] P →ₐ[k] D)
    (hH : ∀ a : P, ∃ s : Set k, s.Infinite ∧ ∀ x ∈ s,
      (F.T Galois.inclusion a).eval (algebraMap k D x) ∈ Set.range e) :
    ∀ a n, (F.T Galois.inclusion a).coeff n ∈ Set.range e := by
  intro a n
  obtain ⟨s,hs,h⟩ := hH a
  exact coeff_mem_of_eval_mem (F.T Galois.inclusion a) (LinearMap.range e.toLinearMap) hs h n

/-- Recover the projection using only scalar specializations, without an
assumption on the individual coefficients. -/
def Actions.of_evaluations [Nontrivial Ω] (F : CM.Torus k D I Γ tau)
    (hc : F.c = Galois.c) (hok : F.ok = Galois.ok)
    (e : Ω ⊗[k] P →ₐ[k] D) (he : Function.Injective e)
    (hj : ∀ a, F.ι a = e (1 ⊗ₜ[k] a))
    (hH : ∀ a : P, ∃ s : Set k, s.Infinite ∧ ∀ x ∈ s,
      (F.T Galois.inclusion a).eval (algebraMap k D x) ∈ Set.range e) : Actions D I :=
  Actions.of_embedded_tensor F hc hok e he hj (coefficients_of_evaluations F e hH)

/-- When the specializations already land in the embedded period ring, the
torus embedding alone suffices. No auxiliary scalar extension is required. -/
def Actions.of_base_evaluations (F : CM.Torus k D I Γ tau)
    (hc : F.c = Galois.c) (hok : F.ok = Galois.ok)
    (hj : ∀ c : k, F.ι (algebraMap k P c) = algebraMap k D c)
    (hH : ∀ a : P, ∃ s : Set k, s.Infinite ∧ ∀ x ∈ s,
      (F.T Galois.inclusion a).eval (algebraMap k D x) ∈ Set.range F.ι) : Actions D I where
  F := F
  complex_conj := hc
  finite_dependence := hok
  scalar := hj
  projection := by
    let j : P →ₐ[k] D := { F.ι with commutes' := hj }
    refine Projection.of_range tau j F.embedding ?_
    intro a n
    obtain ⟨s,hs,h⟩ := hH a
    exact coeff_mem_of_eval_mem (F.T Galois.inclusion a) (LinearMap.range j.toLinearMap) hs h n

end Numbers
end PeriodFactor
