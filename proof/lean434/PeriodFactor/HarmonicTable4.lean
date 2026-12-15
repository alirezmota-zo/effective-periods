import PeriodFactor.HarmonicTable3

/-! Exact reductions for weight 4. The list computations use definitional equality.
Each elimination step and each solved formula is checked in the field ℂ. -/
noncomputable section
namespace PeriodFactor.Harmonic.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem raw4_0 : (2) * (Z [2,2] : ℂ) + (Z [4] : ℂ) = (Z [2] : ℂ) * (Z [2] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2])
    (l := [[2,2],[2,2],[4]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw4_1 : (2) * (Z [2,2] : ℂ) + (4) * (Z [3,1] : ℂ) = (Z [2] : ℂ) * (Z [2] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [2])
    (l := [[2,2],[3,1],[3,1],[3,1],[3,1],[2,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw4_2 : (Z [2,2] : ℂ) + (Z [3,1] : ℂ) + (-1) * (Z [4] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [])
    (s := [[2,2],[3,1],[3,1]])
    (t := [[3,1],[4]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw4_3 : (Z [2,1,1] : ℂ) + (-1) * (Z [2,2] : ℂ) + (-1) * (Z [3,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1])
    (s := [[2,1,1],[2,1,1],[2,1,1]])
    (t := [[2,1,1],[2,1,1],[2,2],[3,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem pivot_z211 : (Z [2,1,1] : ℂ) + (-1) * (Z [2,2] : ℂ) + (-1) * (Z [3,1] : ℂ) = 0 := by
  have e := raw4_3
  linear_combination e

private theorem pivot_z4 : (2) * (Z [2,2] : ℂ) + (Z [4] : ℂ) = (Z [2] : ℂ)^2 := by
  have e := raw4_0
  linear_combination e

private theorem pivot_z31 : (3) * (Z [2,2] : ℂ) + (Z [3,1] : ℂ) = (Z [2] : ℂ)^2 := by
  have e := raw4_2
  linear_combination e + pivot_z4

private theorem pivot_z22 : (-10) * (Z [2,2] : ℂ) = (-3) * (Z [2] : ℂ)^2 := by
  have e := raw4_1
  linear_combination e + (-4) * pivot_z31

theorem value_z22 : (Z [2,2] : ℂ) = (3/10) * (Z [2] : ℂ)^2 := by
  have e := pivot_z22
  linear_combination (-1/10) * e

theorem value_z31 : (Z [3,1] : ℂ) = (1/10) * (Z [2] : ℂ)^2 := by
  have e := pivot_z31
  rw [value_z22] at e
  linear_combination e

theorem value_z4 : (Z [4] : ℂ) = (2/5) * (Z [2] : ℂ)^2 := by
  have e := pivot_z4
  rw [value_z22] at e
  linear_combination e

theorem value_z211 : (Z [2,1,1] : ℂ) = (2/5) * (Z [2] : ℂ)^2 := by
  have e := pivot_z211
  rw [value_z22, value_z31] at e
  linear_combination e

end PeriodFactor.Harmonic.Table
