import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The negative homogeneous part of an infinitesimal action

An effective grading has only nonnegative degrees. For each input of degree i,
keep the output component of degree i - n, using zero when i < n. The result
satisfies the product rule even for a tangent which does not preserve the
grading. For n positive, every nonzero output has strictly smaller degree.
-/

noncomputable section
namespace PeriodFactor.Moving
open Polynomial

structure Grading (k A : Type*) [Field k] [CommRing A] [Algebra k A] where
  H : A →ₐ[k] Polynomial A
  one : ∀ a, (H a).eval 1 = a
  graded : ∀ a i, H ((H a).coeff i) = monomial i ((H a).coeff i)

namespace Grading
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] (G : Grading k A)

private def read (n i : ℕ) : A[X] →ₗ[k] A where
  toFun p := if n ≤ i then p.coeff (i-n) else 0
  map_add' p q := by split <;> simp
  map_smul' c p := by split <;> simp

private theorem read_mul (n i j : ℕ) (p : A[X]) (b : A) :
    read (k := k) n (i+j) (p * monomial j b) = read (k := k) n i p * b := by
  change (if n ≤ i+j then (p * monomial j b).coeff (i+j-n) else 0) =
    (if n ≤ i then p.coeff (i-n) else 0) * b
  by_cases h : n ≤ i
  · rw [if_pos h,if_pos (show n ≤ i+j by omega),
      show i+j-n = i-n+j by omega,coeff_mul_monomial]
  · rw [if_neg h,zero_mul]
    split
    · rw [← C_mul_X_pow_eq_monomial,← mul_assoc,coeff_mul_X_pow',
        if_neg (show ¬ j ≤ i+j-n by omega)]
    · rfl

private def transform (n : ℕ) (D : Module.End k A) : Module.End k A :=
  (lsum fun i => (read n i).comp (G.H.toLinearMap.comp D)).comp G.H.toLinearMap

private theorem transform_apply (n : ℕ) (D : Module.End k A) (a : A) :
    G.transform n D a = ∑ i ∈ (G.H a).support, read (k := k) n i
      (G.H (D ((G.H a).coeff i))) := rfl

/-- The projection to degree change -n, linear both in tangent and input. -/
def part (n : ℕ) : Module.End k (Module.End k A) where
  toFun := G.transform n
  map_add' D E := by
    apply LinearMap.ext
    intro a
    simp only [transform_apply,LinearMap.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c D := by
    apply LinearMap.ext
    intro a
    simp only [transform_apply,RingHom.id_apply,LinearMap.smul_apply,map_smul,Finset.smul_sum]

private theorem part_hom (n : ℕ) (D : Module.End k A) {i : ℕ} {a : A}
    (h : G.H a = monomial i a) :
    G.part n D a = read (k := k) n i (G.H (D a)) := by
  change (G.H a).sum (fun j b => read (k := k) n j (G.H (D b))) = _
  rw [h,sum_monomial_index]
  simp

theorem part_at (n : ℕ) (D : Module.End k A) {i : ℕ} {a : A}
    (h : G.H a = monomial i a) :
    G.part n D a = if n ≤ i then (G.H (D a)).coeff (i-n) else 0 := G.part_hom n D h

theorem part_kill (n : ℕ) (D : Module.End k A) {i : ℕ} {a : A}
    (h : G.H a = monomial i a) (hd : D a = 0) : G.part n D a = 0 := by
  rw [G.part_hom n D h,hd,map_zero,map_zero]

private theorem mul_hom (n : ℕ) (D : Module.End k A)
    (hm : ∀ a b, D (a*b) = a * D b + D a * b)
    {a b : A} {i j : ℕ} (ha : G.H a = monomial i a) (hb : G.H b = monomial j b) :
    G.part n D (a*b) = a * G.part n D b + G.part n D a * b := by
  have hab : G.H (a*b) = monomial (i+j) (a*b) := by
    rw [map_mul,ha,hb,monomial_mul_monomial]
  rw [G.part_hom n D hab,G.part_hom n D ha,G.part_hom n D hb,hm,
    map_add,map_mul,map_mul,ha,hb,map_add,read_mul,mul_comm (monomial i a),
    add_comm i j,read_mul,mul_comm a]

theorem decompose (a : A) : ∑ i ∈ (G.H a).support, (G.H a).coeff i = a := by
  have h := G.one a
  simpa only [eval_eq_sum,one_pow,mul_one,sum_def] using h

theorem part_mul (n : ℕ) (D : Module.End k A)
    (hm : ∀ a b, D (a*b) = a * D b + D a * b) (a b : A) :
    G.part n D (a*b) = a * G.part n D b + G.part n D a * b := by
  have h {x : A} {i : ℕ} (hx : G.H x = monomial i x) :
      G.part n D (x*b) = x * G.part n D b + G.part n D x * b := by
    rw [← G.decompose b,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => G.mul_hom n D hm hx (G.graded b j)
  rw [← G.decompose a,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h (G.graded a i)

theorem part_bound (n : ℕ) (D : Module.End k A) (a : A) (h : G.part n D a ≠ 0) :
    (G.H (G.part n D a)).natDegree + n ≤ (G.H a).natDegree := by
  let m := (G.H (G.part n D a)).natDegree
  have hn : G.H (G.part n D a) ≠ 0 := by
    intro hz
    apply h
    rw [← G.one (G.part n D a),hz,eval_zero]
  have hc : (G.H (G.part n D a)).coeff m ≠ 0 :=
    mem_support_iff.mp (natDegree_mem_support_of_nonzero hn)
  change m + n ≤ (G.H a).natDegree
  by_contra hh
  apply hc
  change (G.H (G.transform n D a)).coeff m = 0
  rw [G.transform_apply,map_sum,finset_sum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hl := le_natDegree_of_mem_supp i hi
  change (G.H (if n ≤ i then (G.H (D ((G.H a).coeff i))).coeff (i-n) else 0)).coeff m = 0
  split
  · rw [G.graded,coeff_monomial,if_neg (by omega)]
  · rw [map_zero,coeff_zero]


/-- The infinitesimal action of a polynomial path based at 1. -/
def tangent (T : A →ₐ[k] A[X]) : Module.End k A :=
  (((leval (1 : A)).comp derivative).restrictScalars k).comp T.toLinearMap

theorem tangent_apply (T : A →ₐ[k] A[X]) (a : A) :
    tangent T a = (derivative (T a)).eval 1 := rfl

theorem tangent_mul (T : A →ₐ[k] A[X]) (ho : ∀ a, (T a).eval 1 = a) (a b : A) :
    tangent T (a*b) = a * tangent T b + tangent T a * b := by
  simp only [tangent_apply,map_mul,derivative_mul,eval_add,eval_mul,ho,add_comm]

theorem tangent_tau (T : A →ₐ[k] A[X]) {τ : A} (ht : T τ = monomial 1 τ) :
    tangent T τ = τ := by
  rw [tangent_apply,ht,derivative_monomial,eval_monomial]
  simp

/-- The negative part already kills Tate. Subtracting a reference tangent
or choosing any pair of commuting paths is unnecessary. -/
theorem part_tau {τ : A} (ht : G.H τ = monomial 1 τ) (n : ℕ) (hn : 0 < n)
    (T : A →ₐ[k] A[X]) (hT : T τ = monomial 1 τ) :
    G.part n (tangent T) τ = 0 := by
  rw [G.part_at n _ ht,tangent_tau T hT,ht,coeff_monomial]
  split_ifs <;> first | rfl | omega

variable {I : Type*}

/-- Finite combinations give a vector space of directions for each n. -/
def directions (n : ℕ) (T : I → A →ₐ[k] A[X]) : (I →₀ k) →ₗ[k] Module.End k A :=
  (G.part n).comp (Finsupp.linearCombination k (fun i => tangent (T i)))

theorem directions_single (n : ℕ) (T : I → A →ₐ[k] A[X]) (i : I) :
    G.directions n T (Finsupp.single i 1) = G.part n (tangent (T i)) := by
  rw [directions,LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul]

theorem directions_mul (n : ℕ) (T : I → A →ₐ[k] A[X])
    (ho : ∀ i a, (T i a).eval 1 = a) (c : I →₀ k) (a b : A) :
    G.directions n T c (a*b) = a * G.directions n T c b + G.directions n T c a * b := by
  refine G.part_mul n _ ?_ a b
  intro x y
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tangent_mul (T i) (ho i),smul_add,smul_mul_assoc,mul_smul_comm]

theorem directions_tau {τ : A} (ht : G.H τ = monomial 1 τ) (n : ℕ) (hn : 0 < n)
    (T : I → A →ₐ[k] A[X]) (hT : ∀ i, T i τ = monomial 1 τ) (c : I →₀ k) :
    G.directions n T c τ = 0 := by
  simp only [directions,LinearMap.comp_apply,Finsupp.linearCombination_apply,
    Finsupp.sum,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [G.part_tau ht n hn (T i) (hT i),smul_zero]

theorem directions_bound (n : ℕ) (T : I → A →ₐ[k] A[X]) (c : I →₀ k) (a : A)
    (h : G.directions n T c a ≠ 0) :
    (G.H (G.directions n T c a)).natDegree + n ≤ (G.H a).natDegree :=
  G.part_bound n _ a h

end Grading
end PeriodFactor.Moving
