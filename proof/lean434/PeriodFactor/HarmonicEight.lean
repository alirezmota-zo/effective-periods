import PeriodFactor.HarmonicRelations
import PeriodFactor.HarmonicDouble
import PeriodFactor.WeightEight

/-! All sixteen weight-eight hypotheses evaluated on actual infinite sums.
The reduction of each finite shuffle or stuffle to its list is by reflexivity. -/
noncomputable section
namespace PeriodFactor.Harmonic

def increasing (w : List ℕ) : ℂ := (Z w.reverse : ℂ)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem row1 : increasing [4,2,2] + increasing [4,1,3] + increasing [3,2,3] + increasing [2,3,3] + increasing [1,4,3] + (-1) * increasing [5,3] + (-1) * increasing [4,4] = 0 := by
  have e := reg_numeric (a := 3) (w := [4])
    (s := [[2,2,4],[3,1,4],[3,1,4],[3,2,3],[3,3,2],[3,4,1],[3,4,1]])
    (t := [[3,1,4],[3,4,1],[3,5],[4,4]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row2 : increasing [4,1,3] + increasing [1,4,3] + increasing [5,3] + increasing [1,3,4] + increasing [1,7] = increasing [1,3] * increasing [4] := by
  have e := stuff_numeric (u := [3,1]) (v := [4])
    (l := [[3,1,4],[3,4,1],[3,5],[4,3,1],[7,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row3 : increasing [5,3] + increasing [3,5] + increasing [8] = increasing [3] * increasing [5] := by
  have e := stuff_numeric (u := [3]) (v := [5])
    (l := [[3,5],[5,3],[8]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row4 : increasing [5,3] + 3 * increasing [4,4] + 7 * increasing [3,5] + 15 * increasing [2,6] + 30 * increasing [1,7] = increasing [3] * increasing [5] := by
  have e := shuf_numeric (u := [3]) (v := [5])
    (l := [[3,5],[4,4],[5,3],[6,2],[7,1],[7,1],[4,4],[5,3],[6,2],[7,1],[7,1],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[4,4],[5,3],[6,2],[7,1],[7,1],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[7,1],[7,1],[6,2],[5,3]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row5 : 2 * increasing [4,2,2] + increasing [2,4,2] + increasing [6,2] + increasing [4,4] = increasing [2] * increasing [4,2] := by
  have e := stuff_numeric (u := [2]) (v := [2,4])
    (l := [[2,2,4],[2,2,4],[2,4,2],[2,6],[4,4]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row6 : increasing [6,2] + increasing [2,6] + increasing [8] = increasing [2] * increasing [6] := by
  have e := stuff_numeric (u := [2]) (v := [6])
    (l := [[2,6],[6,2],[8]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row7 : increasing [2,4,2] + 2 * increasing [2,2,4] + increasing [4,4] + increasing [2,6] = increasing [2] * increasing [2,4] := by
  have e := stuff_numeric (u := [2]) (v := [4,2])
    (l := [[2,4,2],[4,2,2],[4,2,2],[4,4],[6,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row8 : increasing [5,1,2] + increasing [4,2,2] + increasing [3,3,2] + increasing [2,4,2] + increasing [1,5,2] + (-1) * increasing [6,2] + (-1) * increasing [5,3] = 0 := by
  have e := reg_numeric (a := 2) (w := [5])
    (s := [[2,1,5],[2,1,5],[2,2,4],[2,3,3],[2,4,2],[2,5,1],[2,5,1]])
    (t := [[2,1,5],[2,5,1],[2,6],[3,5]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row9 : increasing [5,1,2] + increasing [4,2,2] + increasing [3,3,2] + increasing [2,4,2] + 2 * increasing [1,5,2] + 2 * increasing [4,1,3] + 2 * increasing [3,2,3] + 2 * increasing [2,3,3] + 4 * increasing [1,4,3] + 3 * increasing [3,1,4] + 3 * increasing [2,2,4] + 6 * increasing [1,3,4] + 4 * increasing [2,1,5] + 9 * increasing [1,2,5] + 15 * increasing [1,1,6] = increasing [1,2] * increasing [5] := by
  have e := shuf_numeric (u := [2,1]) (v := [5])
    (l := [[2,1,5],[2,2,4],[2,3,3],[2,4,2],[2,5,1],[2,5,1],[3,1,4],[3,2,3],[3,3,2],[3,4,1],[3,4,1],[4,1,3],[4,2,2],[4,3,1],[4,3,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[3,1,4],[3,2,3],[3,3,2],[3,4,1],[3,4,1],[4,1,3],[4,2,2],[4,3,1],[4,3,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[4,1,3],[4,2,2],[4,3,1],[4,3,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[5,2,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row10 : increasing [4,1,3] + increasing [3,2,3] + increasing [2,3,3] + 2 * increasing [1,4,3] + 3 * increasing [3,1,4] + 3 * increasing [2,2,4] + 7 * increasing [1,3,4] + 6 * increasing [2,1,5] + 16 * increasing [1,2,5] + 30 * increasing [1,1,6] = increasing [1,3] * increasing [4] := by
  have e := shuf_numeric (u := [3,1]) (v := [4])
    (l := [[3,1,4],[3,2,3],[3,3,2],[3,4,1],[3,4,1],[4,1,3],[4,2,2],[4,3,1],[4,3,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[4,1,3],[4,2,2],[4,3,1],[4,3,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[5,2,1],[4,1,3],[4,2,2],[4,3,1],[4,3,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[5,2,1],[5,1,2],[5,2,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[5,2,1],[4,3,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row11 : increasing [1,4,3] + increasing [3,1,4] + increasing [1,3,4] + increasing [4,4] + increasing [1,7] = increasing [3] * increasing [1,4] := by
  have e := stuff_numeric (u := [3]) (v := [4,1])
    (l := [[3,4,1],[4,3,1],[4,1,3],[4,4],[7,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row12 : increasing [1,5,2] + increasing [2,1,5] + increasing [1,2,5] + increasing [3,5] + increasing [1,7] = increasing [2] * increasing [1,5] := by
  have e := stuff_numeric (u := [2]) (v := [5,1])
    (l := [[2,5,1],[5,2,1],[5,1,2],[5,3],[7,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row13 : 2 * increasing [4,4] + 8 * increasing [3,5] + 20 * increasing [2,6] + 40 * increasing [1,7] = increasing [4] * increasing [4] := by
  have e := shuf_numeric (u := [4]) (v := [4])
    (l := [[4,4],[5,3],[6,2],[7,1],[7,1],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[7,1],[7,1],[6,2],[5,3],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[7,1],[7,1],[6,2],[5,3],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[7,1],[7,1],[6,2],[5,3],[7,1],[7,1],[6,2],[5,3],[4,4]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row14 : increasing [3,3,2] + 3 * increasing [3,2,3] + 3 * increasing [2,3,3] + 6 * increasing [1,4,3] + 6 * increasing [3,1,4] + 3 * increasing [2,2,4] + 6 * increasing [1,3,4] = increasing [2] * increasing [3,3] := by
  have e := shuf_numeric (u := [2]) (v := [3,3])
    (l := [[2,3,3],[3,2,3],[4,1,3],[4,1,3],[4,2,2],[4,3,1],[4,3,1],[3,2,3],[4,1,3],[4,1,3],[4,2,2],[4,3,1],[4,3,1],[4,1,3],[4,1,3],[4,2,2],[4,3,1],[4,3,1],[3,2,3],[3,3,2],[3,4,1],[3,4,1],[3,3,2],[3,4,1],[3,4,1],[3,4,1],[3,4,1],[3,3,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row15 : increasing [6,2] + increasing [5,3] + increasing [4,4] + increasing [3,5] + increasing [2,6] + increasing [1,7] + (-1) * increasing [8] = 0 := by
  have e := reg_numeric (a := 7) (w := [])
    (s := [[2,6],[3,5],[4,4],[5,3],[6,2],[7,1],[7,1]])
    (t := [[7,1],[8]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem row16 : increasing [6,2] + 2 * increasing [5,3] + 3 * increasing [4,4] + 4 * increasing [3,5] + 6 * increasing [2,6] + 12 * increasing [1,7] = increasing [2] * increasing [6] := by
  have e := shuf_numeric (u := [2]) (v := [6])
    (l := [[2,6],[3,5],[4,4],[5,3],[6,2],[7,1],[7,1],[3,5],[4,4],[5,3],[6,2],[7,1],[7,1],[4,4],[5,3],[6,2],[7,1],[7,1],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem numerical : 200 * increasing [3,3,2] + 540 * increasing [3,5] =
    WeightEight.lower increasing :=
  WeightEight.certificate increasing row1 row2 row3 row4 row5 row6 row7 row8
    row9 row10 row11 row12 row13 row14 row15 row16

def M (w : List ℕ) : ℂ := Numbers.mzv w.get

theorem evaluation (w : List ℕ) (hw : good w.reverse = true) : increasing w = M w := by
  have e : increasing w = M w.reverse.reverse := Z_mzv (good_adm hw)
  rwa [List.reverse_reverse] at e

theorem lower_evaluation : WeightEight.lower increasing = WeightEight.lower M := by
  unfold WeightEight.lower
  rw [evaluation [1,3] (by decide),
      evaluation [4] (by decide),
      evaluation [3] (by decide),
      evaluation [5] (by decide),
      evaluation [2] (by decide),
      evaluation [4,2] (by decide),
      evaluation [6] (by decide),
      evaluation [2,4] (by decide),
      evaluation [1,2] (by decide),
      evaluation [1,4] (by decide),
      evaluation [1,5] (by decide),
      evaluation [3,3] (by decide)]

theorem numerical_weight_eight :
    200 * Numbers.mzv ([3,3,2] : List ℕ).get + 540 * (Numbers.zeta35 : ℂ) =
      WeightEight.lower M := by
  have h := numerical
  rw [evaluation [3,3,2] (by decide), show increasing [3,5] = _ from Z_35,
    lower_evaluation] at h
  exact h

end PeriodFactor.Harmonic
