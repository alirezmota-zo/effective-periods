import PeriodFactor.HarmonicEight

/-! Reduction to just the lower Hoffman words [2], [3], [3,2]. -/
noncomputable section
namespace PeriodFactor.Harmonic
set_option maxHeartbeats 4000000

theorem low1 : increasing [1,2] + (-1) * increasing [3] = 0 := by
  have e := reg_numeric (a := 2) (w := [])
    (s := [[2,1],[2,1]])
    (t := [[2,1],[3]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low2 : increasing [2,2] + increasing [1,3] + (-1) * increasing [4] = 0 := by
  have e := reg_numeric (a := 3) (w := [])
    (s := [[2,2],[3,1],[3,1]])
    (t := [[3,1],[4]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low3 : 2 * increasing [2,2] + increasing [4] = increasing [2] * increasing [2] := by
  have e := stuff_numeric (u := [2]) (v := [2])
    (l := [[2,2],[2,2],[4]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low4 : 2 * increasing [2,2] + 4 * increasing [1,3] = increasing [2] * increasing [2] := by
  have e := shuf_numeric (u := [2]) (v := [2])
    (l := [[2,2],[3,1],[3,1],[3,1],[3,1],[2,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low5 : increasing [3,2] + increasing [2,3] + increasing [1,4] + (-1) * increasing [5] = 0 := by
  have e := reg_numeric (a := 4) (w := [])
    (s := [[2,3],[3,2],[4,1],[4,1]])
    (t := [[4,1],[5]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low6 : increasing [3,2] + increasing [2,3] + increasing [5] = increasing [2] * increasing [3] := by
  have e := stuff_numeric (u := [2]) (v := [3])
    (l := [[2,3],[3,2],[5]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low7 : increasing [3,2] + 3 * increasing [2,3] + 6 * increasing [1,4] = increasing [2] * increasing [3] := by
  have e := shuf_numeric (u := [2]) (v := [3])
    (l := [[2,3],[3,2],[4,1],[4,1],[3,2],[4,1],[4,1],[4,1],[4,1],[3,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low8 : increasing [4,2] + increasing [3,3] + increasing [2,4] + increasing [1,5] + (-1) * increasing [6] = 0 := by
  have e := reg_numeric (a := 5) (w := [])
    (s := [[2,4],[3,3],[4,2],[5,1],[5,1]])
    (t := [[5,1],[6]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low9 : increasing [4,2] + increasing [2,4] + increasing [6] = increasing [2] * increasing [4] := by
  have e := stuff_numeric (u := [2]) (v := [4])
    (l := [[2,4],[4,2],[6]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low10 : increasing [4,2] + 2 * increasing [3,3] + 4 * increasing [2,4] + 8 * increasing [1,5] = increasing [2] * increasing [4] := by
  have e := shuf_numeric (u := [2]) (v := [4])
    (l := [[2,4],[3,3],[4,2],[5,1],[5,1],[3,3],[4,2],[5,1],[5,1],[4,2],[5,1],[5,1],[5,1],[5,1],[4,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low11 : 2 * increasing [3,3] + increasing [6] = increasing [3] * increasing [3] := by
  have e := stuff_numeric (u := [3]) (v := [3])
    (l := [[3,3],[3,3],[6]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem low12 : 2 * increasing [3,3] + 6 * increasing [2,4] + 12 * increasing [1,5] = increasing [3] * increasing [3] := by
  have e := shuf_numeric (u := [3]) (v := [3])
    (l := [[3,3],[4,2],[5,1],[5,1],[4,2],[5,1],[5,1],[5,1],[5,1],[4,2],[4,2],[5,1],[5,1],[5,1],[5,1],[4,2],[5,1],[5,1],[4,2],[3,3]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  simp only [increasing,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  linear_combination ce

theorem reduce12 : increasing [1,2] = increasing [3] := by
  linear_combination (1) * low1

theorem reduce13 : increasing [1,3] = increasing [2]^2/10 := by
  linear_combination (-1/5) * low2 + (-1/5) * low3 + (3/10) * low4

theorem reduce4 : increasing [4] = 2*increasing [2]^2/5 := by
  linear_combination (-4/5) * low2 + (1/5) * low3 + (1/5) * low4

theorem reduce14 : increasing [1,4] = -increasing [2]*increasing [3]/9 + 4*increasing [3,2]/9 := by
  linear_combination (-1/3) * low5 + (-1/3) * low6 + (2/9) * low7

theorem reduce5 : increasing [5] = 4*increasing [2]*increasing [3]/9 + 2*increasing [3,2]/9 := by
  linear_combination (-2/3) * low5 + (1/3) * low6 + (1/9) * low7

theorem reduce15 : increasing [1,5] = 6*increasing [2]^3/35 - increasing [3]^2/2 := by
  have e1 := low9
  rw [reduce4] at e1
  have e2 := low10
  rw [reduce4] at e2
  linear_combination (-3/7) * low8 + (-2/7) * e1 + (5/7) * e2 + (-1/7) * low11 + (-5/14) * low12

theorem reduce24 : increasing [2,4] = -32*increasing [2]^3/105 + increasing [3]^2 := by
  have e1 := low9
  rw [reduce4] at e1
  have e2 := low10
  rw [reduce4] at e2
  linear_combination (16/21) * low8 + (13/21) * e1 + (-29/21) * e2 + (1/7) * low11 + (6/7) * low12

theorem reduce33 : increasing [3,3] = -4*increasing [2]^3/35 + increasing [3]^2/2 := by
  have e1 := low9
  rw [reduce4] at e1
  have e2 := low10
  rw [reduce4] at e2
  linear_combination (2/7) * low8 + (-1/7) * e1 + (-1/7) * e2 + (3/7) * low11 + (1/14) * low12

theorem reduce42 : increasing [4,2] = 10*increasing [2]^3/21 - increasing [3]^2 := by
  have e1 := low9
  rw [reduce4] at e1
  have e2 := low10
  rw [reduce4] at e2
  linear_combination (-4/21) * low8 + (2/21) * e1 + (23/21) * e2 + (-2/7) * low11 + (-5/7) * low12

theorem reduce6 : increasing [6] = 8*increasing [2]^3/35 := by
  have e1 := low9
  rw [reduce4] at e1
  have e2 := low10
  rw [reduce4] at e2
  linear_combination (-4/7) * low8 + (2/7) * e1 + (2/7) * e2 + (1/7) * low11 + (-1/7) * low12

theorem lower_hoffman : WeightEight.lower increasing =
    6344 * increasing [2]^4 / 35 - 400 * increasing [2] * increasing [3]^2 -
    400 * increasing [3] * increasing [3,2] := by
  unfold WeightEight.lower
  rw [reduce12, reduce13, reduce4, reduce14, reduce5, reduce15, reduce24,
    reduce33, reduce42, reduce6]
  ring

theorem compact_eight :
    200 * (Z [2,3,3] : ℂ) + 540 * (Numbers.zeta35 : ℂ) =
      6344 * (Z [2] : ℂ)^4 / 35 - 400 * (Z [2] : ℂ) * (Numbers.zetaThree : ℂ)^2 -
      400 * (Numbers.zetaThree : ℂ) * (Z [2,3] : ℂ) := by
  rw [← Z_three, ← Z_35]
  exact numerical.trans lower_hoffman

end PeriodFactor.Harmonic
