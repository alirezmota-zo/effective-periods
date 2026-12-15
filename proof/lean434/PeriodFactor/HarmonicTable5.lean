import PeriodFactor.HarmonicTable4

/-! Exact reductions for weight 5. The list computations use definitional equality.
Each elimination step and each solved formula is checked in the field ℂ. -/
noncomputable section
namespace PeriodFactor.Harmonic.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem raw5_0 : (Z [2,3] : ℂ) + (Z [3,2] : ℂ) + (Z [5] : ℂ) = (Z [2] : ℂ) * (Z [3] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [3])
    (l := [[2,3],[3,2],[5]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw5_1 : (Z [2,3] : ℂ) + (3) * (Z [3,2] : ℂ) + (6) * (Z [4,1] : ℂ) = (Z [2] : ℂ) * (Z [3] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [3])
    (l := [[2,3],[3,2],[4,1],[4,1],[3,2],[4,1],[4,1],[4,1],[4,1],[3,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw5_2 : (3) * (Z [2,2,1] : ℂ) + (6) * (Z [3,1,1] : ℂ) + (Z [2,1,2] : ℂ) = (Z [2] : ℂ) * (Z [2,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [2,1])
    (l := [[2,2,1],[3,1,1],[3,1,1],[3,1,1],[3,1,1],[3,1,1],[3,1,1],[2,2,1],[2,2,1],[2,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw5_3 : (Z [2,3] : ℂ) + (Z [3,2] : ℂ) + (Z [4,1] : ℂ) + (-1) * (Z [5] : ℂ) = 0 := by
  have e := reg_numeric (a := 4) (w := [])
    (s := [[2,3],[3,2],[4,1],[4,1]])
    (t := [[4,1],[5]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw5_4 : (Z [2,2,1] : ℂ) + (Z [3,1,1] : ℂ) + (-1) * (Z [3,2] : ℂ) + (-1) * (Z [4,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [1])
    (s := [[2,2,1],[3,1,1],[3,1,1],[3,1,1]])
    (t := [[3,1,1],[3,1,1],[3,2],[4,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw5_5 : (Z [2,1,2] : ℂ) + (Z [2,2,1] : ℂ) + (-1) * (Z [2,3] : ℂ) + (-1) * (Z [3,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [2])
    (s := [[2,1,2],[2,1,2],[2,2,1],[2,2,1]])
    (t := [[2,1,2],[2,2,1],[2,3],[3,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw5_6 : (Z [2,1,1,1] : ℂ) + (-1) * (Z [2,1,2] : ℂ) + (-1) * (Z [2,2,1] : ℂ) + (-1) * (Z [3,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,1])
    (s := [[2,1,1,1],[2,1,1,1],[2,1,1,1],[2,1,1,1]])
    (t := [[2,1,1,1],[2,1,1,1],[2,1,1,1],[2,1,2],[2,2,1],[3,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem pivot_z2111 : (Z [2,1,1,1] : ℂ) + (-1) * (Z [2,1,2] : ℂ) + (-1) * (Z [2,2,1] : ℂ) + (-1) * (Z [3,1,1] : ℂ) = 0 := by
  have e := raw5_6
  linear_combination e

private theorem pivot_z5 : (Z [3,2] : ℂ) + (Z [5] : ℂ) = (Z [2] : ℂ) * (Z [3] : ℂ) + (-1) * (Z [2,3] : ℂ) := by
  have e := raw5_0
  linear_combination e

private theorem pivot_z41 : (2) * (Z [3,2] : ℂ) + (Z [4,1] : ℂ) = (Z [2] : ℂ) * (Z [3] : ℂ) + (-2) * (Z [2,3] : ℂ) := by
  have e := raw5_3
  linear_combination e + pivot_z5

private theorem pivot_z32 : (-9) * (Z [3,2] : ℂ) = (-5) * (Z [2] : ℂ) * (Z [3] : ℂ) + (11) * (Z [2,3] : ℂ) := by
  have e := raw5_1
  linear_combination e + (-6) * pivot_z41

private theorem pivot_z212 : (Z [2,1,2] : ℂ) + (Z [2,2,1] : ℂ) = (5/9) * (Z [2] : ℂ) * (Z [3] : ℂ) + (-2/9) * (Z [2,3] : ℂ) := by
  have e := raw5_5
  linear_combination e + (-1/9) * pivot_z32

private theorem pivot_z221 : (Z [2,2,1] : ℂ) + (Z [3,1,1] : ℂ) = (4/9) * (Z [2] : ℂ) * (Z [3] : ℂ) + (-7/9) * (Z [2,3] : ℂ) := by
  have e := raw5_4
  linear_combination e + pivot_z41 + (1/9) * pivot_z32

private theorem pivot_z311 : (4) * (Z [3,1,1] : ℂ) = (-4/9) * (Z [2] : ℂ) * (Z [3] : ℂ) + (16/9) * (Z [2,3] : ℂ) := by
  have e := raw5_2
  rw [value_z21] at e
  linear_combination e + (-1) * pivot_z212 + (-2) * pivot_z221

theorem value_z311 : (Z [3,1,1] : ℂ) = (-1/9) * (Z [2] : ℂ) * (Z [3] : ℂ) + (4/9) * (Z [2,3] : ℂ) := by
  have e := pivot_z311
  linear_combination (1/4) * e

theorem value_z221 : (Z [2,2,1] : ℂ) = (5/9) * (Z [2] : ℂ) * (Z [3] : ℂ) + (-11/9) * (Z [2,3] : ℂ) := by
  have e := pivot_z221
  rw [value_z311] at e
  linear_combination e

theorem value_z212 : (Z [2,1,2] : ℂ) = (Z [2,3] : ℂ) := by
  have e := pivot_z212
  rw [value_z221] at e
  linear_combination e

theorem value_z32 : (Z [3,2] : ℂ) = (5/9) * (Z [2] : ℂ) * (Z [3] : ℂ) + (-11/9) * (Z [2,3] : ℂ) := by
  have e := pivot_z32
  linear_combination (-1/9) * e

theorem value_z41 : (Z [4,1] : ℂ) = (-1/9) * (Z [2] : ℂ) * (Z [3] : ℂ) + (4/9) * (Z [2,3] : ℂ) := by
  have e := pivot_z41
  rw [value_z32] at e
  linear_combination e

theorem value_z5 : (Z [5] : ℂ) = (4/9) * (Z [2] : ℂ) * (Z [3] : ℂ) + (2/9) * (Z [2,3] : ℂ) := by
  have e := pivot_z5
  rw [value_z32] at e
  linear_combination e

theorem value_z2111 : (Z [2,1,1,1] : ℂ) = (4/9) * (Z [2] : ℂ) * (Z [3] : ℂ) + (2/9) * (Z [2,3] : ℂ) := by
  have e := pivot_z2111
  rw [value_z212, value_z221, value_z311] at e
  linear_combination e

end PeriodFactor.Harmonic.Table
