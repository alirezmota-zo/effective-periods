import PeriodFactor.HarmonicTable5

/-! Exact reductions for weight 6. The list computations use definitional equality.
Each elimination step and each solved formula is checked in the field ℂ. -/
noncomputable section
namespace PeriodFactor.Harmonic.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem raw6_0 : (2) * (Z [3,3] : ℂ) + (Z [6] : ℂ) = (Z [3] : ℂ) * (Z [3] : ℂ) := by
  have e := stuff_numeric (u := [3]) (v := [3])
    (l := [[3,3],[3,3],[6]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw6_1 : (Z [2,4] : ℂ) + (Z [4,2] : ℂ) + (Z [6] : ℂ) = (Z [2] : ℂ) * (Z [4] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [4])
    (l := [[2,4],[4,2],[6]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw6_2 : (3) * (Z [2,2,2] : ℂ) + (Z [2,4] : ℂ) + (Z [4,2] : ℂ) = (Z [2] : ℂ) * (Z [2,2] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2,2])
    (l := [[2,2,2],[2,2,2],[2,2,2],[2,4],[4,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw6_3 : (2) * (Z [3,3] : ℂ) + (6) * (Z [4,2] : ℂ) + (12) * (Z [5,1] : ℂ) = (Z [3] : ℂ) * (Z [3] : ℂ) := by
  have e := shuf_numeric (u := [3]) (v := [3])
    (l := [[3,3],[4,2],[5,1],[5,1],[4,2],[5,1],[5,1],[5,1],[5,1],[4,2],[4,2],[5,1],[5,1],[5,1],[5,1],[4,2],[5,1],[5,1],[4,2],[3,3]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw6_4 : (2) * (Z [2,1,2,1] : ℂ) + (6) * (Z [2,2,1,1] : ℂ) + (12) * (Z [3,1,1,1] : ℂ) = (Z [2,1] : ℂ) * (Z [2,1] : ℂ) := by
  have e := shuf_numeric (u := [2,1]) (v := [2,1])
    (l := [[2,1,2,1],[2,2,1,1],[2,2,1,1],[2,2,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[2,2,1,1],[2,2,1,1],[2,2,1,1],[2,1,2,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw6_5 : (Z [2,4] : ℂ) + (2) * (Z [3,3] : ℂ) + (4) * (Z [4,2] : ℂ) + (8) * (Z [5,1] : ℂ) = (Z [2] : ℂ) * (Z [4] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [4])
    (l := [[2,4],[3,3],[4,2],[5,1],[5,1],[3,3],[4,2],[5,1],[5,1],[4,2],[5,1],[5,1],[5,1],[5,1],[4,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw6_6 : (Z [2,3,1] : ℂ) + (4) * (Z [3,2,1] : ℂ) + (9) * (Z [4,1,1] : ℂ) + (Z [3,1,2] : ℂ) = (Z [2] : ℂ) * (Z [3,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [3,1])
    (l := [[2,3,1],[3,2,1],[4,1,1],[4,1,1],[4,1,1],[3,2,1],[4,1,1],[4,1,1],[4,1,1],[4,1,1],[4,1,1],[4,1,1],[3,2,1],[3,2,1],[3,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw6_7 : (3) * (Z [2,2,2] : ℂ) + (4) * (Z [3,1,2] : ℂ) + (4) * (Z [3,2,1] : ℂ) + (4) * (Z [2,3,1] : ℂ) = (Z [2] : ℂ) * (Z [2,2] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [2,2])
    (l := [[2,2,2],[3,1,2],[3,1,2],[3,2,1],[3,2,1],[3,1,2],[3,1,2],[3,2,1],[3,2,1],[2,2,2],[2,3,1],[2,3,1],[2,3,1],[2,3,1],[2,2,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw6_8 : (4) * (Z [2,2,1,1] : ℂ) + (8) * (Z [3,1,1,1] : ℂ) + (2) * (Z [2,1,2,1] : ℂ) + (Z [2,1,1,2] : ℂ) = (Z [2] : ℂ) * (Z [2,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [2,1,1])
    (l := [[2,2,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[2,2,1,1],[2,2,1,1],[2,2,1,1],[2,1,2,1],[2,1,2,1],[2,1,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw6_9 : (Z [2,4] : ℂ) + (Z [3,3] : ℂ) + (Z [4,2] : ℂ) + (Z [5,1] : ℂ) + (-1) * (Z [6] : ℂ) = 0 := by
  have e := reg_numeric (a := 5) (w := [])
    (s := [[2,4],[3,3],[4,2],[5,1],[5,1]])
    (t := [[5,1],[6]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw6_10 : (Z [2,3,1] : ℂ) + (Z [3,2,1] : ℂ) + (Z [4,1,1] : ℂ) + (-1) * (Z [4,2] : ℂ) + (-1) * (Z [5,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 4) (w := [1])
    (s := [[2,3,1],[3,2,1],[4,1,1],[4,1,1],[4,1,1]])
    (t := [[4,1,1],[4,1,1],[4,2],[5,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw6_11 : (Z [2,2,2] : ℂ) + (Z [3,1,2] : ℂ) + (Z [3,2,1] : ℂ) + (-1) * (Z [3,3] : ℂ) + (-1) * (Z [4,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [2])
    (s := [[2,2,2],[3,1,2],[3,1,2],[3,2,1],[3,2,1]])
    (t := [[3,1,2],[3,2,1],[3,3],[4,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw6_12 : (Z [2,2,1,1] : ℂ) + (Z [3,1,1,1] : ℂ) + (-1) * (Z [3,1,2] : ℂ) + (-1) * (Z [3,2,1] : ℂ) + (-1) * (Z [4,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [1,1])
    (s := [[2,2,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,1,1]])
    (t := [[3,1,1,1],[3,1,1,1],[3,1,1,1],[3,1,2],[3,2,1],[4,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw6_13 : (Z [2,1,3] : ℂ) + (Z [2,2,2] : ℂ) + (Z [2,3,1] : ℂ) + (-1) * (Z [2,4] : ℂ) + (-1) * (Z [3,3] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [3])
    (s := [[2,1,3],[2,1,3],[2,2,2],[2,3,1],[2,3,1]])
    (t := [[2,1,3],[2,3,1],[2,4],[3,3]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw6_14 : (Z [2,1,2,1] : ℂ) + (Z [2,2,1,1] : ℂ) + (-1) * (Z [2,2,2] : ℂ) + (-1) * (Z [2,3,1] : ℂ) + (-1) * (Z [3,2,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [2,1])
    (s := [[2,1,2,1],[2,1,2,1],[2,2,1,1],[2,2,1,1],[2,2,1,1]])
    (t := [[2,1,2,1],[2,2,1,1],[2,2,1,1],[2,2,2],[2,3,1],[3,2,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw6_15 : (Z [2,1,1,1,1] : ℂ) + (-1) * (Z [2,1,1,2] : ℂ) + (-1) * (Z [2,1,2,1] : ℂ) + (-1) * (Z [2,2,1,1] : ℂ) + (-1) * (Z [3,1,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,1,1])
    (s := [[2,1,1,1,1],[2,1,1,1,1],[2,1,1,1,1],[2,1,1,1,1],[2,1,1,1,1]])
    (t := [[2,1,1,1,1],[2,1,1,1,1],[2,1,1,1,1],[2,1,1,1,1],[2,1,1,2],[2,1,2,1],[2,2,1,1],[3,1,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem pivot_z21111 : (Z [2,1,1,1,1] : ℂ) + (-1) * (Z [2,1,1,2] : ℂ) + (-1) * (Z [2,1,2,1] : ℂ) + (-1) * (Z [2,2,1,1] : ℂ) + (-1) * (Z [3,1,1,1] : ℂ) = 0 := by
  have e := raw6_15
  linear_combination e

private theorem pivot_z2112 : (Z [2,1,1,2] : ℂ) + (2) * (Z [2,1,2,1] : ℂ) + (4) * (Z [2,2,1,1] : ℂ) + (8) * (Z [3,1,1,1] : ℂ) = (2/5) * (Z [2] : ℂ)^3 := by
  have e := raw6_8
  rw [value_z211] at e
  linear_combination e

private theorem pivot_z213 : (Z [2,1,3] : ℂ) + (Z [2,2,2] : ℂ) + (Z [2,3,1] : ℂ) + (-1) * (Z [2,4] : ℂ) + (-1) * (Z [3,3] : ℂ) = 0 := by
  have e := raw6_13
  linear_combination e

private theorem pivot_z6 : (2) * (Z [3,3] : ℂ) + (Z [6] : ℂ) = (Z [3] : ℂ)^2 := by
  have e := raw6_0
  linear_combination e

private theorem pivot_z2121 : (2) * (Z [2,1,2,1] : ℂ) + (6) * (Z [2,2,1,1] : ℂ) + (12) * (Z [3,1,1,1] : ℂ) = (Z [3] : ℂ)^2 := by
  have e := raw6_4
  rw [value_z21] at e
  linear_combination e

private theorem pivot_z2211 : (Z [2,2,1,1] : ℂ) + (Z [3,1,1,1] : ℂ) + (-1) * (Z [3,1,2] : ℂ) + (-1) * (Z [3,2,1] : ℂ) + (-1) * (Z [4,1,1] : ℂ) = 0 := by
  have e := raw6_12
  linear_combination e

private theorem pivot_z3111 : (-1) * (Z [2,2,2] : ℂ) + (-1) * (Z [2,3,1] : ℂ) + (-4) * (Z [3,1,1,1] : ℂ) + (-2) * (Z [3,1,2] : ℂ) + (-3) * (Z [3,2,1] : ℂ) + (-2) * (Z [4,1,1] : ℂ) = (-1/2) * (Z [3] : ℂ)^2 := by
  have e := raw6_14
  linear_combination e + (-1/2) * pivot_z2121 + (2) * pivot_z2211

private theorem pivot_z411 : (Z [2,3,1] : ℂ) + (Z [3,1,2] : ℂ) + (4) * (Z [3,2,1] : ℂ) + (9) * (Z [4,1,1] : ℂ) = (1/10) * (Z [2] : ℂ)^3 := by
  have e := raw6_6
  rw [value_z31] at e
  linear_combination e

private theorem pivot_z231 : (3) * (Z [2,2,2] : ℂ) + (4) * (Z [2,3,1] : ℂ) + (4) * (Z [3,1,2] : ℂ) + (4) * (Z [3,2,1] : ℂ) = (3/10) * (Z [2] : ℂ)^3 := by
  have e := raw6_7
  rw [value_z22] at e
  linear_combination e

private theorem pivot_z222 : (3) * (Z [2,2,2] : ℂ) + (Z [2,4] : ℂ) + (Z [4,2] : ℂ) = (3/10) * (Z [2] : ℂ)^3 := by
  have e := raw6_2
  rw [value_z22] at e
  linear_combination e

private theorem pivot_z321 : (2/9) * (Z [2,4] : ℂ) + (-1) * (Z [3,1,2] : ℂ) + (-1/3) * (Z [3,2,1] : ℂ) + (-7/9) * (Z [4,2] : ℂ) + (-1) * (Z [5,1] : ℂ) = (-1/90) * (Z [2] : ℂ)^3 := by
  have e := raw6_10
  linear_combination e + (-1/9) * pivot_z411 + (-2/9) * pivot_z231 + (2/9) * pivot_z222

private theorem pivot_z312 : (1/3) * (Z [2,4] : ℂ) + (-2) * (Z [3,1,2] : ℂ) + (-1) * (Z [3,3] : ℂ) + (-11/3) * (Z [4,2] : ℂ) + (-3) * (Z [5,1] : ℂ) = (-2/15) * (Z [2] : ℂ)^3 := by
  have e := raw6_11
  linear_combination e + (-1/3) * pivot_z222 + (3) * pivot_z321

private theorem pivot_z24 : (Z [2,4] : ℂ) + (-2) * (Z [3,3] : ℂ) + (Z [4,2] : ℂ) = (2/5) * (Z [2] : ℂ)^3 + (-1) * (Z [3] : ℂ)^2 := by
  have e := raw6_1
  rw [value_z4] at e
  linear_combination e + (-1) * pivot_z6

private theorem pivot_z51 : (5) * (Z [3,3] : ℂ) + (Z [5,1] : ℂ) = (-2/5) * (Z [2] : ℂ)^3 + (2) * (Z [3] : ℂ)^2 := by
  have e := raw6_9
  linear_combination e + pivot_z6 + (-1) * pivot_z24

private theorem pivot_z42 : (-36) * (Z [3,3] : ℂ) + (3) * (Z [4,2] : ℂ) = (16/5) * (Z [2] : ℂ)^3 + (-15) * (Z [3] : ℂ)^2 := by
  have e := raw6_5
  rw [value_z4] at e
  linear_combination e + (-1) * pivot_z24 + (-8) * pivot_z51

private theorem pivot_z33 : (14) * (Z [3,3] : ℂ) = (-8/5) * (Z [2] : ℂ)^3 + (7) * (Z [3] : ℂ)^2 := by
  have e := raw6_3
  linear_combination e + (-12) * pivot_z51 + (-2) * pivot_z42

theorem value_z33 : (Z [3,3] : ℂ) = (-4/35) * (Z [2] : ℂ)^3 + (1/2) * (Z [3] : ℂ)^2 := by
  have e := pivot_z33
  linear_combination (1/14) * e

theorem value_z42 : (Z [4,2] : ℂ) = (-32/105) * (Z [2] : ℂ)^3 + (Z [3] : ℂ)^2 := by
  have e := pivot_z42
  rw [value_z33] at e
  linear_combination (1/3) * e

theorem value_z51 : (Z [5,1] : ℂ) = (6/35) * (Z [2] : ℂ)^3 + (-1/2) * (Z [3] : ℂ)^2 := by
  have e := pivot_z51
  rw [value_z33] at e
  linear_combination e

theorem value_z24 : (Z [2,4] : ℂ) = (10/21) * (Z [2] : ℂ)^3 + (-1) * (Z [3] : ℂ)^2 := by
  have e := pivot_z24
  rw [value_z33, value_z42] at e
  linear_combination e

theorem value_z312 : (Z [3,1,2] : ℂ) = (53/105) * (Z [2] : ℂ)^3 + (-3/2) * (Z [3] : ℂ)^2 := by
  have e := pivot_z312
  rw [value_z24, value_z33, value_z42, value_z51] at e
  linear_combination (-1/2) * e

theorem value_z321 : (Z [3,2,1] : ℂ) = (-29/30) * (Z [2] : ℂ)^3 + (3) * (Z [3] : ℂ)^2 := by
  have e := pivot_z321
  rw [value_z24, value_z312, value_z42, value_z51] at e
  linear_combination (-3) * e

theorem value_z222 : (Z [2,2,2] : ℂ) = (3/70) * (Z [2] : ℂ)^3 := by
  have e := pivot_z222
  rw [value_z24, value_z42] at e
  linear_combination (1/3) * e

theorem value_z231 : (Z [2,3,1] : ℂ) = (53/105) * (Z [2] : ℂ)^3 + (-3/2) * (Z [3] : ℂ)^2 := by
  have e := pivot_z231
  rw [value_z222, value_z312, value_z321] at e
  linear_combination (1/4) * e

theorem value_z411 : (Z [4,1,1] : ℂ) = (23/70) * (Z [2] : ℂ)^3 + (-1) * (Z [3] : ℂ)^2 := by
  have e := pivot_z411
  rw [value_z231, value_z312, value_z321] at e
  linear_combination (1/9) * e

theorem value_z3111 : (Z [3,1,1,1] : ℂ) = (6/35) * (Z [2] : ℂ)^3 + (-1/2) * (Z [3] : ℂ)^2 := by
  have e := pivot_z3111
  rw [value_z222, value_z231, value_z312, value_z321, value_z411] at e
  linear_combination (-1/4) * e

theorem value_z2211 : (Z [2,2,1,1] : ℂ) = (-32/105) * (Z [2] : ℂ)^3 + (Z [3] : ℂ)^2 := by
  have e := pivot_z2211
  rw [value_z3111, value_z312, value_z321, value_z411] at e
  linear_combination e

theorem value_z2121 : (Z [2,1,2,1] : ℂ) = (-4/35) * (Z [2] : ℂ)^3 + (1/2) * (Z [3] : ℂ)^2 := by
  have e := pivot_z2121
  rw [value_z2211, value_z3111] at e
  linear_combination (1/2) * e

theorem value_z6 : (Z [6] : ℂ) = (8/35) * (Z [2] : ℂ)^3 := by
  have e := pivot_z6
  rw [value_z33] at e
  linear_combination e

theorem value_z213 : (Z [2,1,3] : ℂ) = (-13/70) * (Z [2] : ℂ)^3 + (Z [3] : ℂ)^2 := by
  have e := pivot_z213
  rw [value_z222, value_z231, value_z24, value_z33] at e
  linear_combination e

theorem value_z2112 : (Z [2,1,1,2] : ℂ) = (10/21) * (Z [2] : ℂ)^3 + (-1) * (Z [3] : ℂ)^2 := by
  have e := pivot_z2112
  rw [value_z2121, value_z2211, value_z3111] at e
  linear_combination e

theorem value_z21111 : (Z [2,1,1,1,1] : ℂ) = (8/35) * (Z [2] : ℂ)^3 := by
  have e := pivot_z21111
  rw [value_z2112, value_z2121, value_z2211, value_z3111] at e
  linear_combination e

end PeriodFactor.Harmonic.Table
