import PeriodFactor.HarmonicEight

/-! Exact reductions for weight 3. The list computations use definitional equality.
Each elimination step and each solved formula is checked in the field ℂ. -/
noncomputable section
namespace PeriodFactor.Harmonic.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem raw3_0 : (Z [2,1] : ℂ) + (-1) * (Z [3] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [])
    (s := [[2,1],[2,1]])
    (t := [[2,1],[3]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem pivot_z21 : (Z [2,1] : ℂ) = (Z [3] : ℂ) := by
  have e := raw3_0
  linear_combination e

theorem value_z21 : (Z [2,1] : ℂ) = (Z [3] : ℂ) := by
  have e := pivot_z21
  linear_combination e

end PeriodFactor.Harmonic.Table
