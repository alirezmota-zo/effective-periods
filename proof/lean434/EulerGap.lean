import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Basic

/-! # Detecting normalized entries by conjugation of the Euler operator

For a weight-increasing unitriangular matrix N, a lower-algebra
change of rows A, and q = A N, we compare q E q⁻¹ - E with the entries
of N in weight gap n. All congruences are additive differences in the
subalgebra S. Its underlying vector space need not be an ideal.
-/

noncomputable section
namespace NumericalBridge.EulerGap
open Matrix Finset
variable {ι k K : Type*} [Field k] [Field K] [Algebra k K]
  {w : ι → ℕ} {A N q V : Matrix ι ι K} {n : ℕ}

structure Shape (w : ι → ℕ) (M : Matrix ι ι K) : Prop where
  diag : ∀ i, M i i = 1
  zero : ∀ i j, i ≠ j → w j ≤ w i → M i j = 0

variable [Fintype ι]

theorem Shape.mul (a : Shape w A) (b : Shape w N) : Shape w (A*N) := by
  constructor
  · intro i
    rw [Matrix.mul_apply,Finset.sum_eq_single i,a.diag,b.diag,mul_one]
    · intro u _ h
      rcases le_total (w u) (w i) with e | e
      · rw [a.zero i u h.symm e,zero_mul]
      · rw [b.zero u i h e,mul_zero]
    · simp
  · intro i j hij e
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hi : i = u
    · subst u
      rw [b.zero _ _ hij e,mul_zero]
    by_cases hj : u = j
    · subst u
      rw [a.zero _ _ hij e,zero_mul]
    rcases le_total (w u) (w i) with hu | hu
    · rw [a.zero i u hi hu,zero_mul]
    · rw [b.zero u j hj (e.trans hu),mul_zero]

variable (S : Subalgebra k K)

/-- Entries in strictly smaller positive gaps belong to S. -/
def Below (w : ι → ℕ) (n : ℕ) (M : Matrix ι ι K) : Prop :=
  ∀ i j, w i < w j → w j - w i < n → M i j ∈ S

theorem change_rows (a : Shape w A) (b : Shape w N)
    (ha : ∀ i j, A i j ∈ S) (small : Below S w n N)
    {i j : ι} (h : w j - w i ≤ n) :
    (A*N) i j - N i j ∈ S := by
  classical
  rw [Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    a.diag,one_mul,add_sub_cancel_left]
  refine S.sum_mem fun u hu => ?_
  rcases lt_or_ge (w i) (w u) with t | t
  case inr =>
    rw [a.zero i u (Finset.mem_erase.mp hu).1.symm t,zero_mul]
    exact S.zero_mem
  apply S.mul_mem (ha i u)
  by_cases e : u = j
  · rw [e,b.diag]
    exact S.one_mem
  rcases lt_or_ge (w u) (w j) with h' | h'
  · exact small u j h' (by omega)
  · rw [b.zero _ _ e h']
    exact S.zero_mem

variable [DecidableEq ι]

def euler (w : ι → ℕ) : Matrix ι ι K := diagonal fun i => (w i : K)

def response (w : ι → ℕ) (q V : Matrix ι ι K) : Matrix ι ι K :=
  q * euler w * V - euler w

theorem recursion (b : Shape w q) (hv : V*q = 1) (i j : ι) :
    response w q V i j =
      ((w j : K) - (w i : K)) * q i j -
        ∑ l ∈ univ.erase j, response w q V i l * q l j := by
  have e : response w q V * q = q * euler w - euler w * q := by
    rw [response,Matrix.sub_mul,Matrix.mul_assoc _ V q,hv,Matrix.mul_one]
  have f := congrArg (fun B : Matrix ι ι K => B i j) e
  try dsimp only at f
  rw [Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    b.diag,mul_one,Matrix.sub_apply,euler,mul_diagonal,diagonal_mul,mul_comm (q i j),
    ← sub_mul] at f
  exact eq_sub_of_add_eq f

theorem response_zero (b : Shape w q) (hv : V*q = 1)
    {i j : ι} (h : w j ≤ w i) : response w q V i j = 0 := by
  induction j using (measure w).wf.induction with
  | h j ih =>
    rw [recursion b hv,Finset.sum_eq_zero,sub_zero]
    · by_cases e : i = j
      · rw [e,sub_self,zero_mul]
      · rw [b.zero i j e h,mul_zero]
    intro l hl
    rcases lt_or_ge (w l) (w j) with hl' | hl'
    · rw [ih l hl' (by omega),zero_mul]
    · rw [b.zero l j (Finset.mem_erase.mp hl).1 hl',mul_zero]

theorem response_congr (b : Shape w q) (hv : V*q = 1) (small : Below S w n q)
    {i j : ι} (h : w j - w i ≤ n) :
    response w q V i j - ((w j : K) - (w i : K))*q i j ∈ S := by
  induction j using (measure w).wf.induction with
  | h j ih =>
    rw [recursion b hv,sub_right_comm,sub_self,zero_sub]
    refine S.neg_mem (S.sum_mem fun l hl => ?_)
    rcases lt_or_ge (w l) (w j) with hl' | hl'
    case inr =>
      rw [b.zero l j (Finset.mem_erase.mp hl).1 hl',mul_zero]
      exact S.zero_mem
    rcases lt_or_ge (w i) (w l) with hi | hi
    case inr =>
      rw [response_zero b hv hi,zero_mul]
      exact S.zero_mem
    have e := ih l hl' (by omega)
    have f := S.mul_mem (S.sub_mem (S.natCast_mem (w l)) (S.natCast_mem (w i)))
        (small i l hi (by omega))
    have m := S.add_mem e f
    rw [sub_add_cancel] at m
    exact S.mul_mem m (small l j hl' (by omega))

/-- The degree-n response differs from n times the normalized entry by a
member of S. V is any left inverse, with no sparsity conditions on V. -/
theorem congruence (a : Shape w A) (b : Shape w N)
    (ha : ∀ i j, A i j ∈ S) (small : Below S w n N)
    (hv : V*(A*N) = 1) {i j : ι} (gap : w j = w i + n) :
    response w (A*N) V i j - (n:K)*N i j ∈ S := by
  have sm : Below S w n (A*N) := by
    intro u v lt h
    have e := S.add_mem (change_rows S a b ha small h.le) (small u v lt h)
    rwa [sub_add_cancel] at e
  have h : w j - w i ≤ n := by omega
  have e := response_congr S (a.mul b) hv sm h
  rw [gap,Nat.cast_add,add_sub_cancel_left] at e
  have f := S.mul_mem (S.natCast_mem n) (change_rows S a b ha small h)
  rw [mul_sub] at f
  simpa only [sub_add_sub_cancel] using S.add_mem e f

/-- One common matrix tests every finite linear combination at this
gap. Coefficients lie in the ground field, so division by n stays in S. -/
theorem separates [CharZero k] (a : Shape w A) (b : Shape w N)
    (ha : ∀ i j, A i j ∈ S) (small : Below S w n N)
    (hv : V*(A*N) = 1) (hn : 0 < n)
    {σ : Type*} (s : Finset σ) (i j : σ → ι) (c : σ → k)
    (gap : ∀ u ∈ s, w (j u) = w (i u) + n)
    (outside : (∑ u ∈ s, c u • N (i u) (j u)) ∉ S) :
    (∑ u ∈ s, c u • response w (A*N) V (i u) (j u)) ≠ 0 := by
  intro h
  have m := S.sum_mem (t := s) (fun u hu =>
    S.smul_mem (congruence S a b ha small hv (gap u hu)) (c u))
  simp only [smul_sub,Finset.sum_sub_distrib,h,zero_sub] at m
  have f : ∀ x : K, ∀ r : k, r • ((n : K) * x) = (n : k) • (r • x) := by
    intro x r
    simp only [Algebra.smul_def,map_natCast]
    exact mul_left_comm _ _ _
  apply outside
  have e := S.neg_mem m
  rw [neg_neg] at e
  have g : (n : k) • (∑ u ∈ s, c u • N (i u) (j u)) ∈ S := by
    rw [Finset.smul_sum]
    simpa only [f] using e
  have nz : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa only [inv_smul_smul₀ nz] using S.smul_mem g (n:k)⁻¹

end NumericalBridge.EulerGap

#print axioms NumericalBridge.EulerGap.congruence
#print axioms NumericalBridge.EulerGap.separates
