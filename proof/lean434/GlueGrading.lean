import PeriodFactor.GradedPart
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Gluing finite spectral decompositions of a doubling endomorphism

Evaluating a decomposition at powers of two recovers the iterates of the
endomorphism. Scalar-valued linear functionals separate the coefficients,
so these values determine the polynomial even when the algebra has zero
divisors. Uniqueness then forces all algebra and grading identities.
-/

noncomputable section
namespace PeriodFactor.Moving.Grading
open Polynomial

private theorem dyadic_ext (k : Type*) [Field k] [CharZero k] {A : Type*}
    [CommRing A] [Algebra k A] {p q : A[X]}
    (h : ∀ n : ℕ, p.eval (2^n) = q.eval (2^n)) : p = q := by
  have inf : Set.Infinite (Set.range fun n : ℕ => (2 : k)^n) := by
    apply Set.infinite_range_of_injective
    intro m n he
    apply (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective
    apply Nat.cast_injective (R := k)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using he
  suffices ∀ t : A[X], (∀ n : ℕ, t.eval (2^n) = 0) → t = 0 by
    exact sub_eq_zero.mp (this (p-q) fun n => by rw [eval_sub, h, sub_self])
  intro t ht
  ext i
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  let r : k[X] := ∑ j ∈ t.support, monomial j (φ (t.coeff j))
  have hr : r = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply inf.mono
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_setOf_eq, IsRoot.def]
    unfold r
    rw [eval_finset_sum]
    have e := congrArg φ (ht n)
    rw [eval_eq_sum, Polynomial.sum, map_sum, map_zero] at e
    refine (Finset.sum_congr rfl ?_).trans e
    intro j _
    rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def,
      map_pow, map_pow, map_ofNat, mul_comm]
  by_cases hi : i ∈ t.support
  · have e := congrArg (fun u : k[X] => u.coeff i) hr
    simpa [r, coeff_monomial, hi] using e
  · rw [notMem_support_iff.mp hi, map_zero]

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {F : A →ₐ[k] A} {p : A[X]} {a : A}

private theorem eval_dyadic (hp : p.eval 1 = a)
    (he : ∀ j, F (p.coeff j) = (2 : A)^j * p.coeff j) (n : ℕ) :
    p.eval (2^n) = (F^n) a := by
  induction n with
  | zero => rw [pow_zero, pow_zero, AlgHom.one_apply, hp]
  | succ n ih =>
    rw [pow_succ' F, AlgHom.mul_apply, ← ih, eval_eq_sum, eval_eq_sum, Polynomial.sum,
      Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_mul, he, map_pow, map_pow, map_ofNat, pow_succ' (2 : A), mul_pow,
      mul_left_comm, mul_assoc]

variable [CharZero k]

/-- A single doubling map determines every homogeneous decomposition. -/
theorem eq_of_doubling (G : Grading k A) (h : ∀ a, (G.H a).eval 2 = F a)
    (hp : p.eval 1 = a) (he : ∀ j, F (p.coeff j) = (2 : A)^j * p.coeff j) :
    G.H a = p := by
  have e (j : ℕ) : F ((G.H a).coeff j) = (2 : A)^j * (G.H a).coeff j := by
    rw [← h, G.graded, eval_monomial, mul_comm]
  exact dyadic_ext k fun n => (eval_dyadic (G.one a) e n).trans (eval_dyadic hp he n).symm

theorem monomial_of_doubling (G : Grading k A) (h : ∀ a, (G.H a).eval 2 = F a)
    {j : ℕ} (he : F a = (2 : A)^j * a) : G.H a = monomial j a := by
  apply G.eq_of_doubling h
  · rw [eval_monomial, one_pow, mul_one]
  · intro i
    by_cases hi : j = i
    · subst i
      rwa [coeff_monomial_same]
    · rw [coeff_monomial, if_neg hi, map_zero, mul_zero]

/-- Elementwise finite decompositions suffice to construct a global grading. -/
theorem of_doubling (F : A →ₐ[k] A)
    (h : ∀ a, ∃ p : A[X], p.eval 1 = a ∧ ∀ j, F (p.coeff j) = (2 : A)^j * p.coeff j) :
    ∃ G : Grading k A, ∀ a, (G.H a).eval 2 = F a := by
  choose H done eig using h
  have ev (a : A) (n : ℕ) : (H a).eval (2^n) = (F^n) a :=
    eval_dyadic (done a) (eig a) n
  let B : A →ₐ[k] A[X] :=
    { toFun := H
      map_one' := dyadic_ext k fun n => by rw [ev, map_one, eval_one]
      map_zero' := dyadic_ext k fun n => by rw [ev, map_zero, eval_zero]
      map_add' := fun a b => dyadic_ext k fun n => by rw [eval_add, ev, ev, ev, map_add]
      map_mul' := fun a b => dyadic_ext k fun n => by rw [eval_mul, ev, ev, ev, map_mul]
      commutes' := fun r => dyadic_ext k fun n => by
        rw [ev, AlgHom.commutes, Polynomial.algebraMap_apply, eval_C] }
  have graded (a : A) (j : ℕ) : B ((B a).coeff j) = monomial j ((B a).coeff j) := by
    change H ((H a).coeff j) = monomial j ((H a).coeff j)
    apply dyadic_ext k
    intro n
    rw [ev, eval_monomial]
    induction n with
    | zero => rw [pow_zero, pow_zero, AlgHom.one_apply, one_pow, mul_one]
    | succ n ih =>
      rw [pow_succ' F, AlgHom.mul_apply, ih, map_mul, eig, map_pow, map_pow, map_ofNat,
        pow_succ' (2 : A), mul_pow, mul_left_comm, mul_assoc]
  refine ⟨⟨B, done, graded⟩, ?_⟩
  intro a
  change (H a).eval 2 = F a
  simpa only [pow_one] using ev a 1

end PeriodFactor.Moving.Grading
