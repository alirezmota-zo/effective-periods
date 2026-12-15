import SegmentBettiInertia
import SegmentColumns

/-!
# Betti transfer for adapted columns on a finite puncture alphabet

The endpoint-indexed input consists of actual traversal series, closed under
concatenation and reversal. At each pole one positive loop is enough. Its
truncation has the specified exponential of the local residue. The rational
span, the logarithmic generator, every conjugated generator and all truncated
word columns are constructed below.
-/
noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence
open Curves Curves.Series MixedTate Groups
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {ι E : Type} {x y z : E} {r : ι → E} {n : ℕ}
namespace Traverse
variable (T : Traverse ι E)

/-- Truncated rational path space, defined by the same span as PathRat. -/
def rat (x y : E) (n : ℕ) : Submodule ℚ (TWords ℂ ι n) :=
  Submodule.span ℚ (cut n '' T.visit x y)

theorem mem {V : Words ℂ ι} (h : V ∈ T.visit x y) (n : ℕ) : cut n V ∈ T.rat x y n :=
  Submodule.subset_span ⟨V, h, rfl⟩

theorem mul_mem {U V : TWords ℂ ι n} (hU : U ∈ T.rat y z n) (hV : V ∈ T.rat x y n) :
    U * V ∈ T.rat x z n := by
  induction hU using Submodule.span_induction with
  | mem W hW =>
    obtain ⟨w,hw,rfl⟩ := hW
    induction hV using Submodule.span_induction with
    | mem R hR =>
      obtain ⟨u,hu,rfl⟩ := hR
      rw [← map_mul]
      exact T.mem (T.join hw hu) n
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul a _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ha
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul a _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ha

/-- A connector to a pole and its reverse supply the zero-winding loop. -/
theorem loop_one {V : Words ℂ ι} (hv : V ∈ T.visit x y) (hs : IsShuffle V) :
    (1 : Words ℂ ι) ∈ T.visit y y := by
  have hu : IsUnit V := Series.isUnit_iff.mpr (by rw [hs.aug]; exact isUnit_one)
  have e : V * antipode V = 1 := by
    apply hu.mul_left_inj.mp
    rw [mul_assoc, hs.antipode_mul, mul_one, one_mul]
  rw [← e]
  exact T.join hv (T.rev hv)

theorem inertia {V : Words ℂ ι} (hv : V ∈ T.visit x y) (hs : IsShuffle V) (i : ι)
    (hi : ∃ W ∈ T.visit y y, cut n W = IsNilpotent.exp (tatePeriod • (X i : TWords ℂ ι n))) :
    (tatePeriod • X i : TWords ℂ ι n) ∈ T.rat y y n := by
  obtain ⟨W,hW,eW⟩ := hi
  apply exponent_mem (x := tatePeriod • X i) ⟨n+1,Series.pow_eq_zero (by simp)⟩
  intro m
  rw [← eW, ← map_pow]
  apply T.mem
  induction m with
  | zero => rw [pow_zero]; exact T.loop_one hv hs
  | succ m ih => rw [pow_succ]; exact T.join ih hW

variable {A : Words ℂ ι} {C : ι → Words ℂ ι}

theorem gen_mem (hc : ∀ i, IsShuffle (C i)) (hC : ∀ i, C i ∈ T.visit x (r i))
    (hi : ∀ i, ∃ W ∈ T.visit (r i) (r i),
      cut n W = IsNilpotent.exp (tatePeriod • (X i : TWords ℂ ι n))) (i : ι) :
    tatePeriod • cut n (gen C i) ∈ T.rat x x n := by
  rw [gen,map_mul,map_mul,cut,trunc_X,← smul_mul_assoc,← mul_smul_comm]
  exact T.mul_mem (T.mul_mem (T.mem (T.rev (hC i)) n)
    (T.inertia (hC i) (hc i) i (hi i))) (T.mem (hC i) n)

theorem column_mem (hc : ∀ i, IsShuffle (C i)) (hA : A ∈ T.visit x y)
    (hC : ∀ i, C i ∈ T.visit x (r i)) (hi : ∀ i, ∃ W ∈ T.visit (r i) (r i),
      cut n W = IsNilpotent.exp (tatePeriod • (X i : TWords ℂ ι n))) (l : List ι) :
    tatePeriod ^ l.length • cut n (column A C l) ∈ T.rat x y n := by
  induction l using List.reverseRecOn with
  | nil => simpa [column] using T.mem hA n
  | append_singleton l i ih =>
    have e : column A C (l ++ [i]) = column A C l * gen C i := by
      simp [column,mul_assoc]
    rw [e, map_mul, List.length_append, List.length_singleton, pow_succ,
      ← smul_smul, ← mul_smul_comm, ← smul_mul_assoc]
    exact T.mul_mem ih (T.gen_mem hc hC hi i)

variable [DecidableEq ι] [Fintype ι]

theorem coeff_mem (M : TMatrix (Curves.Word ι n))
    (hb : ∀ W ∈ T.visit x y, (cut n W).coeff ∈ bettiSpace M)
    {V : TWords ℂ ι n} (hv : V ∈ T.rat x y n) : V.coeff ∈ bettiSpace M := by
  let L : TWords ℂ ι n →ₗ[ℚ] (Curves.Word ι n → ℂ) := (Series.coeffEquivₗ ℚ).toLinearMap
  have hle : T.rat x y n ≤ (bettiSpace M).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨W,hW,rfl⟩
    exact hb W hW
  exact hle hv

theorem betti_eq (ha : IsShuffle A) (hc : ∀ i, IsShuffle (C i))
    (hA : A ∈ T.visit x y) (hC : ∀ i, C i ∈ T.visit x (r i))
    (hi : ∀ i, ∃ W ∈ T.visit (r i) (r i),
      cut n W = IsNilpotent.exp (tatePeriod • (X i : TWords ℂ ι n)))
    (M : TMatrix (Curves.Word ι n)) (hb : ∀ W ∈ T.visit x y, (cut n W).coeff ∈ bettiSpace M) :
    bettiSpace (adapted A C ha hc n) = bettiSpace M := by
  letI : FiniteDimensional ℚ (bettiSpace M) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range M.P.val.col)
  apply Submodule.eq_of_le_of_finrank_eq _ ((betti_dimension _).trans (betti_dimension M).symm)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have e : (adapted A C ha hc n).P.val.col j =
      (tatePeriod ^ j.val.length • cut n (column A C j.val)).coeff := by
    funext i
    rw [coeff_eq, Series.smul_apply, cut, trunc_apply _ _ i.isLe]
    rfl
  rw [e]
  exact T.coeff_mem M hb (T.column_mem hc hA hC hi j.val)

end Traverse
end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.Traverse.betti_eq
