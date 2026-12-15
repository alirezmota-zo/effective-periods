import BettiTransfer
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Recovering the infinitesimal inertia generator from one actual loop

In a truncated word algebra the exponential of a zero-augmentation element
is polynomial in the winding number. Rational linear functionals vanishing on
all natural powers of the loop vanish on its degree-one coefficient. Thus the
logarithmic generator is in the rational span without a logarithm assumption.
-/

noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence
open Curves Curves.Series MixedTate Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

section
open Polynomial
variable {R : Type} [Ring R] [Algebra ℚ R]

private theorem exp_nat (x : R) (hx : IsNilpotent x) (m : ℕ) :
    IsNilpotent.exp ((m:ℚ) • x) = (IsNilpotent.exp x)^m := by
  have hn (r : ℚ) : IsNilpotent (r • x) := by
    obtain ⟨n,h⟩ := hx
    exact ⟨n,by rw [smul_pow,h,smul_zero]⟩
  induction m with
  | zero => rw [Nat.cast_zero,zero_smul,IsNilpotent.exp_zero,pow_zero]
  | succ m ih =>
    rw [Nat.cast_succ,add_smul,one_smul,IsNilpotent.exp_add_of_commute
      ((Commute.refl x).smul_left _) (hn _) hx,ih,pow_succ]

/-- In any rational algebra a subspace containing all iterates of the
unipotent exponential contains the nilpotent exponent itself. -/
theorem exponent_mem {x : R} (hx : IsNilpotent x) (S : Submodule ℚ R)
    (h : ∀ m : ℕ, (IsNilpotent.exp x)^m ∈ S) : x ∈ S := by
  by_contra hne
  obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_notMem hne
  obtain ⟨n,hn⟩ := hx
  let p : Polynomial ℚ := ∑ i ∈ Finset.range (n+2),
    Polynomial.C ((i.factorial : ℚ)⁻¹ * L (x^i)) * Polynomial.X^i
  have hp (m : ℕ) : p.eval (m:ℚ) = 0 := by
    have hm : L (IsNilpotent.exp ((m:ℚ) • x)) = 0 := by
      rw [exp_nat x ⟨n,hn⟩]
      exact hker (h m)
    have he : ((m:ℚ) • x)^(n+2) = 0 := by rw [smul_pow,pow_add x,hn,zero_mul,smul_zero]
    rw [IsNilpotent.exp_eq_sum he, map_sum] at hm
    unfold p
    rw [eval_finset_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hm
    rw [eval_mul, eval_C, eval_pow, Polynomial.eval_X, smul_pow, map_smul, map_smul,
      smul_eq_mul,smul_eq_mul]
    ring
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨m,rfl⟩
    exact hp m
  have h1 : p.coeff 1 = L x := by
    unfold p
    rw [Polynomial.finset_sum_coeff,Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp
    intro i _ hi
    rw [coeff_C_mul_X_pow,if_neg hi.symm]
  apply hL
  rw [← h1, hz, coeff_zero]

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Rational independence follows from complex independence of the columns. -/
theorem betti_dimension (M : TMatrix ι) :
    Module.finrank ℚ (bettiSpace M) = Fintype.card ι :=
  finrank_span_eq_card ((Matrix.linearIndependent_cols_iff_isUnit.mpr M.P.isUnit).restrict_scalars' ℚ)

/-- An inclusion in the opposite direction is sufficient for Betti transfer. -/
theorem reverse_transfer {p : RSys.Pred qbar HT} (cl : p.TensorClosed)
    (M N : TMatrix ι) (hg : p M.toSys) (hb : bettiSpace N ≤ bettiSpace M)
    (hd : M.deg = N.deg) : p N.toSys := by
  letI : FiniteDimensional ℚ (bettiSpace M) := FiniteDimensional.span_of_finite ℚ (Set.finite_range M.P.val.col)
  have he : bettiSpace N = bettiSpace M :=
    Submodule.eq_of_le_of_finrank_eq hb ((betti_dimension N).trans (betti_dimension M).symm)
  exact betti_transfer cl M N hg he.symm hd

#print axioms exponent_mem
#print axioms reverse_transfer
end NumericalBridge.Segment
