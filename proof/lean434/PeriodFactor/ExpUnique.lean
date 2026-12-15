import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Uniqueness of exponential polynomials on the natural numbers

The shift E acts on a summand bⁿ p(n) by replacing p(X) with b p(X+1).
Thus E − c decreases the degree of the term with base c, and its action
on terms with a different base has trivial kernel. We use induction on the
number of bases and then on the degree of the term being removed.
-/

namespace PeriodFactor.ExpUnique
noncomputable section
open Polynomial Finset
variable {k ι : Type*} [CommRing k] [IsDomain k]

/-- Polynomial coefficient after applying E − c to the term with base b. -/
def step (c b : k) (p : k[X]) : k[X] := C b * taylor 1 p - C c * p

theorem step_lt {c : k} {p : k[X]} (hc : c ≠ 0) (hp : p ≠ 0) :
    (step c c p).degree < p.degree := by
  rw [step,← mul_sub,degree_C_mul hc]
  have h := degree_sub_lt (degree_taylor p 1) ((taylor_eq_zero 1 p).not.mpr hp)
    (leadingCoeff_taylor 1 p)
  rwa [degree_taylor] at h

theorem eq_zero_of_step {c b : k} {p : k[X]} (hbc : b ≠ c) (h : step c b p = 0) :
    p = 0 := by
  have e := congrArg leadingCoeff (sub_eq_zero.mp h)
  simp only [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_taylor] at e
  exact leadingCoeff_eq_zero.mp
    ((mul_eq_zero.mp (show (b - c) * p.leadingCoeff = 0 by rw [sub_mul,e,sub_self])).resolve_left
      (sub_ne_zero.mpr hbc))

omit [IsDomain k] in
theorem step_sum {s : Finset ι} {b : ι → k} {p : ι → k[X]}
    (h : ∀ n : ℕ, ∑ i ∈ s, b i ^ n * (p i).eval (n : k) = 0) (c : k) (n : ℕ) :
    ∑ i ∈ s, b i ^ n * (step c (b i) (p i)).eval (n : k) = 0 := by
  calc
    _ = (∑ i ∈ s, b i ^ (n+1) * (p i).eval ((n+1 : ℕ) : k)) -
        c * (∑ i ∈ s, b i ^ n * (p i).eval (n : k)) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [step,eval_sub,eval_mul,eval_mul,eval_C,eval_C,taylor_apply,eval_comp,
        eval_add,eval_X,eval_C,Nat.cast_succ,pow_succ,mul_sub,mul_assoc,mul_left_comm c]
    _ = 0 := by rw [h,h,mul_zero,sub_zero]

variable [CharZero k]

/-- An identically zero finite exponential polynomial with distinct nonzero
bases has zero polynomial coefficient at each base. -/
theorem unique (s : Finset ι) (b : ι → k) (p : ι → k[X])
    (hb : ∀ i ∈ s, b i ≠ 0) (hinj : Set.InjOn b ↑s)
    (h : ∀ n : ℕ, ∑ i ∈ s, b i ^ n * (p i).eval (n : k) = 0) :
    ∀ i ∈ s, p i = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    have hba := hb a (mem_insert_self _ _)
    have hbs : ∀ i ∈ s, b i ≠ 0 := fun i hi => hb i (mem_insert_of_mem hi)
    have his : Set.InjOn b ↑s := hinj.mono (by
      intro i hi
      exact mem_insert_of_mem hi)
    have tail : ∀ i ∈ s, p i = 0 := by
      induction p using
          (InvImage.wf (fun q : ι → k[X] => (q a).degree) wellFounded_lt).induction with
      | h p rec =>
        by_cases hp : p a = 0
        · apply ih p hbs his
          intro n
          simpa only [sum_insert ha,hp,eval_zero,mul_zero,zero_add] using h n
        · let q := fun i => step (b a) (b i) (p i)
          have hq := rec q (step_lt hba hp) (step_sum h (b a))
          intro i hi
          refine eq_zero_of_step ?_ (hq i hi)
          intro he
          have eq := hinj (mem_insert_of_mem hi) (mem_insert_self _ _) he
          exact ha (eq ▸ hi)
    intro i hi
    obtain rfl | hi := mem_insert.mp hi
    · apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono
      rintro _ ⟨n,rfl⟩
      have e := h n
      rw [sum_insert ha,Finset.sum_eq_zero (fun j hj => by rw [tail j hj,eval_zero,mul_zero]),
        add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero n hba)
    · exact tail i hi

end
end PeriodFactor.ExpUnique
