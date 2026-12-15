import BettiRows

/-! # Adapted columns for arbitrary finite puncture alphabets -/
noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence Curves Curves.Series Groups MixedTate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000

variable {ι : Type} (A : Words ℂ ι) (C : ι → Words ℂ ι)

def gen (i : ι) := antipode (C i) * X i * C i
def column (l : List ι) := A * (l.map (gen C)).prod
theorem aug_gen (i : ι) : aug (gen C i) = 0 := by simp [gen]

theorem gen_order (hc : ∀ i, IsShuffle (C i)) (i : ι) :
    (gen C i - X i).OrderGE 2 := by
  have h : (C i - 1).OrderGE 1 := by rw [orderGE_one,map_sub,(hc i).aug,map_one,sub_self]
  have g : (antipode (C i) - 1).OrderGE 1 := by
    rw [orderGE_one,map_sub,aug_antipode,(hc i).aug,map_one,sub_self]
  rw [gen,show antipode (C i) * X i * C i - X i =
    (antipode (C i)-1) * X i * C i + X i * (C i-1) by noncomm_ring]
  exact ((g.mul (orderGE_X _)).mul_right _).add ((orderGE_X _).mul h)

theorem prod_order (hc : ∀ i, IsShuffle (C i)) (l : List ι) :
    ((l.map (gen C)).prod - W l).OrderGE (l.length + 1) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, W_cons, List.length_cons,
        show gen C b * (l.map (gen C)).prod - X b * W l =
          (gen C b - X b) * (l.map (gen C)).prod + X b * ((l.map (gen C)).prod - W l) from by
            rw [sub_mul, mul_sub]; abel]
    exact (((gen_order C hc b).mul (orderGE_prod (aug_gen C) l)).mono (by omega)).add
      (((orderGE_X b).mul ih).mono (by omega))

theorem column_order (ha : IsShuffle A) (hc : ∀ i, IsShuffle (C i)) (l : List ι) :
    (column A C l - W l).OrderGE (l.length + 1) := by
  rw [column, show A * (l.map (gen C)).prod - W l =
    (A - 1) * (l.map (gen C)).prod + ((l.map (gen C)).prod - W l) from by
      rw [sub_mul, one_mul]; abel]
  exact ((((orderGE_one.mpr (show aug (A-1) = 0 by rw [map_sub,ha.aug,map_one,sub_self]))).mul (orderGE_prod (aug_gen C) l)).mono (by omega)).add
    (prod_order C hc l)

theorem column_nil : column A C [] = A := by simp [column]

variable [DecidableEq ι] [Fintype ι]

def adapted (ha : IsShuffle A) (hc : ∀ i, IsShuffle (C i)) (n : ℕ) : TMatrix (Curves.Word ι n) :=
  .ofMatrix (fun i => i.val.length)
    (Matrix.of fun i j => tatePeriod ^ j.val.length * column A C j i)
    (by
      intro i j hij
      dsimp only at hij
      have he := column_order A C ha hc j.val i.val (by omega)
      rw [Series.sub_apply, W_apply, sub_eq_zero] at he
      rw [Matrix.of_apply, he]
      simp only [← BWord.ext_iff, iff_true_intro (show Bound.top.Allows i.val.length from trivial),
        and_true, eq_comm (a:=j) (b:=i)]
      split
      · subst j; simp
      · simp)

theorem adapted_entry (ha : IsShuffle A) (hc : ∀ i, IsShuffle (C i)) (n)
    (i j : Curves.Word ι n) :
    (adapted A C ha hc n).P.val i j = tatePeriod ^ j.val.length * column A C j i := rfl

theorem scaled (ha : IsShuffle A) (hc : ∀ i, IsShuffle (C i)) (n)
    (i j : Curves.Word ι n) :
    entryRow (adapted A C ha hc n) i j = column A C i j := by
  rw [entryRow,adapted_entry]
  change _ / tatePeriod ^ (i.val.length : ℤ) = _
  rw [zpow_natCast,mul_div_cancel_left₀ _ (pow_ne_zero _ tatePeriod_ne_zero)]

end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.adapted
#print axioms NumericalBridge.Segment.scaled
