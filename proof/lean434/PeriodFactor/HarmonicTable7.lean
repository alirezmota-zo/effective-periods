import PeriodFactor.HarmonicTable6

/-! Exact reductions for weight 7. The list computations use definitional equality.
Each elimination step and each solved formula is checked in the field ℂ. -/
noncomputable section
namespace PeriodFactor.Harmonic.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem raw7_0 : (Z [2,5] : ℂ) + (Z [5,2] : ℂ) + (Z [7] : ℂ) = (Z [2] : ℂ) * (Z [5] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [5])
    (l := [[2,5],[5,2],[7]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_1 : (Z [3,4] : ℂ) + (Z [4,3] : ℂ) + (Z [7] : ℂ) = (Z [3] : ℂ) * (Z [4] : ℂ) := by
  have e := stuff_numeric (u := [3]) (v := [4])
    (l := [[3,4],[4,3],[7]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_2 : (Z [2,3,2] : ℂ) + (2) * (Z [3,2,2] : ℂ) + (Z [3,4] : ℂ) + (Z [5,2] : ℂ) = (Z [2] : ℂ) * (Z [3,2] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [3,2])
    (l := [[2,3,2],[3,2,2],[3,2,2],[3,4],[5,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_3 : (2) * (Z [2,2,3] : ℂ) + (Z [2,3,2] : ℂ) + (Z [2,5] : ℂ) + (Z [4,3] : ℂ) = (Z [2] : ℂ) * (Z [2,3] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2,3])
    (l := [[2,2,3],[2,2,3],[2,3,2],[2,5],[4,3]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_4 : (2) * (Z [3,3,1] : ℂ) + (Z [3,1,3] : ℂ) + (Z [3,4] : ℂ) + (Z [6,1] : ℂ) = (Z [3] : ℂ) * (Z [3,1] : ℂ) := by
  have e := stuff_numeric (u := [3]) (v := [3,1])
    (l := [[3,3,1],[3,3,1],[3,1,3],[3,4],[6,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_5 : (Z [3,4] : ℂ) + (4) * (Z [4,3] : ℂ) + (10) * (Z [5,2] : ℂ) + (20) * (Z [6,1] : ℂ) = (Z [3] : ℂ) * (Z [4] : ℂ) := by
  have e := shuf_numeric (u := [3]) (v := [4])
    (l := [[3,4],[4,3],[5,2],[6,1],[6,1],[4,3],[5,2],[6,1],[6,1],[5,2],[6,1],[6,1],[6,1],[6,1],[5,2],[4,3],[5,2],[6,1],[6,1],[5,2],[6,1],[6,1],[6,1],[6,1],[5,2],[5,2],[6,1],[6,1],[6,1],[6,1],[5,2],[6,1],[6,1],[5,2],[4,3]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_6 : (4) * (Z [2,1,2,1,1] : ℂ) + (10) * (Z [2,2,1,1,1] : ℂ) + (20) * (Z [3,1,1,1,1] : ℂ) + (Z [2,1,1,2,1] : ℂ) = (Z [2,1] : ℂ) * (Z [2,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2,1]) (v := [2,1,1])
    (l := [[2,1,2,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,1,2,1,1],[2,1,2,1,1],[2,1,2,1,1],[2,1,1,2,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_7 : (Z [2,4,1] : ℂ) + (Z [4,2,1] : ℂ) + (Z [4,1,2] : ℂ) + (Z [4,3] : ℂ) + (Z [6,1] : ℂ) = (Z [2] : ℂ) * (Z [4,1] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [4,1])
    (l := [[2,4,1],[4,2,1],[4,1,2],[4,3],[6,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_8 : (Z [2,1,4] : ℂ) + (Z [2,4,1] : ℂ) + (Z [2,5] : ℂ) + (Z [4,2,1] : ℂ) + (Z [6,1] : ℂ) = (Z [2,1] : ℂ) * (Z [4] : ℂ) := by
  have e := stuff_numeric (u := [2,1]) (v := [4])
    (l := [[2,1,4],[2,4,1],[2,5],[4,2,1],[6,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_9 : (3) * (Z [2,2,2,1] : ℂ) + (Z [2,2,1,2] : ℂ) + (Z [2,2,3] : ℂ) + (Z [2,4,1] : ℂ) + (Z [4,2,1] : ℂ) = (Z [2] : ℂ) * (Z [2,2,1] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2,2,1])
    (l := [[2,2,2,1],[2,2,2,1],[2,2,2,1],[2,2,1,2],[2,2,3],[2,4,1],[4,2,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_10 : (2) * (Z [2,2,1,2] : ℂ) + (2) * (Z [2,1,2,2] : ℂ) + (Z [2,1,4] : ℂ) + (Z [2,3,2] : ℂ) + (Z [4,1,2] : ℂ) = (Z [2] : ℂ) * (Z [2,1,2] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2,1,2])
    (l := [[2,2,1,2],[2,2,1,2],[2,1,2,2],[2,1,2,2],[2,1,4],[2,3,2],[4,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_11 : (Z [2,5] : ℂ) + (2) * (Z [3,4] : ℂ) + (3) * (Z [4,3] : ℂ) + (5) * (Z [5,2] : ℂ) + (10) * (Z [6,1] : ℂ) = (Z [2] : ℂ) * (Z [5] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [5])
    (l := [[2,5],[3,4],[4,3],[5,2],[6,1],[6,1],[3,4],[4,3],[5,2],[6,1],[6,1],[4,3],[5,2],[6,1],[6,1],[5,2],[6,1],[6,1],[6,1],[6,1],[5,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_12 : (Z [2,4,1] : ℂ) + (2) * (Z [3,3,1] : ℂ) + (5) * (Z [4,2,1] : ℂ) + (12) * (Z [5,1,1] : ℂ) + (Z [4,1,2] : ℂ) = (Z [2] : ℂ) * (Z [4,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [4,1])
    (l := [[2,4,1],[3,3,1],[4,2,1],[5,1,1],[5,1,1],[5,1,1],[3,3,1],[4,2,1],[5,1,1],[5,1,1],[5,1,1],[4,2,1],[5,1,1],[5,1,1],[5,1,1],[5,1,1],[5,1,1],[5,1,1],[4,2,1],[4,2,1],[4,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_13 : (Z [2,3,2] : ℂ) + (4) * (Z [3,2,2] : ℂ) + (6) * (Z [4,1,2] : ℂ) + (6) * (Z [4,2,1] : ℂ) + (4) * (Z [3,3,1] : ℂ) = (Z [2] : ℂ) * (Z [3,2] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [3,2])
    (l := [[2,3,2],[3,2,2],[4,1,2],[4,1,2],[4,2,1],[4,2,1],[3,2,2],[4,1,2],[4,1,2],[4,2,1],[4,2,1],[4,1,2],[4,1,2],[4,2,1],[4,2,1],[3,2,2],[3,3,1],[3,3,1],[3,3,1],[3,3,1],[3,2,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_14 : (Z [2,3,1,1] : ℂ) + (5) * (Z [3,2,1,1] : ℂ) + (12) * (Z [4,1,1,1] : ℂ) + (2) * (Z [3,1,2,1] : ℂ) + (Z [3,1,1,2] : ℂ) = (Z [2] : ℂ) * (Z [3,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [3,1,1])
    (l := [[2,3,1,1],[3,2,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1],[3,2,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1],[3,2,1,1],[3,2,1,1],[3,2,1,1],[3,1,2,1],[3,1,2,1],[3,1,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_15 : (4) * (Z [2,2,2,1] : ℂ) + (4) * (Z [3,1,2,1] : ℂ) + (6) * (Z [3,2,1,1] : ℂ) + (6) * (Z [2,3,1,1] : ℂ) + (Z [2,2,1,2] : ℂ) = (Z [2] : ℂ) * (Z [2,2,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [2,2,1])
    (l := [[2,2,2,1],[3,1,2,1],[3,1,2,1],[3,2,1,1],[3,2,1,1],[3,2,1,1],[3,1,2,1],[3,1,2,1],[3,2,1,1],[3,2,1,1],[3,2,1,1],[2,2,2,1],[2,3,1,1],[2,3,1,1],[2,3,1,1],[2,3,1,1],[2,3,1,1],[2,3,1,1],[2,2,2,1],[2,2,2,1],[2,2,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_16 : (5) * (Z [2,2,1,1,1] : ℂ) + (10) * (Z [3,1,1,1,1] : ℂ) + (3) * (Z [2,1,2,1,1] : ℂ) + (2) * (Z [2,1,1,2,1] : ℂ) + (Z [2,1,1,1,2] : ℂ) = (Z [2] : ℂ) * (Z [2,1,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [2,1,1,1])
    (l := [[2,2,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,1,2,1,1],[2,1,2,1,1],[2,1,2,1,1],[2,1,1,2,1],[2,1,1,2,1],[2,1,1,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw7_17 : (Z [2,5] : ℂ) + (Z [3,4] : ℂ) + (Z [4,3] : ℂ) + (Z [5,2] : ℂ) + (Z [6,1] : ℂ) + (-1) * (Z [7] : ℂ) = 0 := by
  have e := reg_numeric (a := 6) (w := [])
    (s := [[2,5],[3,4],[4,3],[5,2],[6,1],[6,1]])
    (t := [[6,1],[7]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_18 : (Z [2,4,1] : ℂ) + (Z [3,3,1] : ℂ) + (Z [4,2,1] : ℂ) + (Z [5,1,1] : ℂ) + (-1) * (Z [5,2] : ℂ) + (-1) * (Z [6,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 5) (w := [1])
    (s := [[2,4,1],[3,3,1],[4,2,1],[5,1,1],[5,1,1],[5,1,1]])
    (t := [[5,1,1],[5,1,1],[5,2],[6,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_19 : (Z [2,3,2] : ℂ) + (Z [3,2,2] : ℂ) + (Z [4,1,2] : ℂ) + (Z [4,2,1] : ℂ) + (-1) * (Z [4,3] : ℂ) + (-1) * (Z [5,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 4) (w := [2])
    (s := [[2,3,2],[3,2,2],[4,1,2],[4,1,2],[4,2,1],[4,2,1]])
    (t := [[4,1,2],[4,2,1],[4,3],[5,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_20 : (Z [2,3,1,1] : ℂ) + (Z [3,2,1,1] : ℂ) + (Z [4,1,1,1] : ℂ) + (-1) * (Z [4,1,2] : ℂ) + (-1) * (Z [4,2,1] : ℂ) + (-1) * (Z [5,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 4) (w := [1,1])
    (s := [[2,3,1,1],[3,2,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1],[4,1,1,1]])
    (t := [[4,1,1,1],[4,1,1,1],[4,1,1,1],[4,1,2],[4,2,1],[5,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_21 : (Z [2,2,3] : ℂ) + (Z [3,1,3] : ℂ) + (Z [3,2,2] : ℂ) + (Z [3,3,1] : ℂ) + (-1) * (Z [3,4] : ℂ) + (-1) * (Z [4,3] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [3])
    (s := [[2,2,3],[3,1,3],[3,1,3],[3,2,2],[3,3,1],[3,3,1]])
    (t := [[3,1,3],[3,3,1],[3,4],[4,3]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_22 : (Z [2,2,2,1] : ℂ) + (Z [3,1,2,1] : ℂ) + (Z [3,2,1,1] : ℂ) + (-1) * (Z [3,2,2] : ℂ) + (-1) * (Z [3,3,1] : ℂ) + (-1) * (Z [4,2,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [2,1])
    (s := [[2,2,2,1],[3,1,2,1],[3,1,2,1],[3,2,1,1],[3,2,1,1],[3,2,1,1]])
    (t := [[3,1,2,1],[3,2,1,1],[3,2,1,1],[3,2,2],[3,3,1],[4,2,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_23 : (Z [2,2,1,2] : ℂ) + (Z [3,1,1,2] : ℂ) + (Z [3,1,2,1] : ℂ) + (-1) * (Z [3,1,3] : ℂ) + (-1) * (Z [3,2,2] : ℂ) + (-1) * (Z [4,1,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [1,2])
    (s := [[2,2,1,2],[3,1,1,2],[3,1,1,2],[3,1,1,2],[3,1,2,1],[3,1,2,1]])
    (t := [[3,1,1,2],[3,1,1,2],[3,1,2,1],[3,1,3],[3,2,2],[4,1,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_24 : (Z [2,2,1,1,1] : ℂ) + (Z [3,1,1,1,1] : ℂ) + (-1) * (Z [3,1,1,2] : ℂ) + (-1) * (Z [3,1,2,1] : ℂ) + (-1) * (Z [3,2,1,1] : ℂ) + (-1) * (Z [4,1,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [1,1,1])
    (s := [[2,2,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1]])
    (t := [[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,1,1],[3,1,1,2],[3,1,2,1],[3,2,1,1],[4,1,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_25 : (Z [2,1,3,1] : ℂ) + (Z [2,2,2,1] : ℂ) + (Z [2,3,1,1] : ℂ) + (-1) * (Z [2,3,2] : ℂ) + (-1) * (Z [2,4,1] : ℂ) + (-1) * (Z [3,3,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [3,1])
    (s := [[2,1,3,1],[2,1,3,1],[2,2,2,1],[2,3,1,1],[2,3,1,1],[2,3,1,1]])
    (t := [[2,1,3,1],[2,3,1,1],[2,3,1,1],[2,3,2],[2,4,1],[3,3,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_26 : (Z [2,1,2,2] : ℂ) + (Z [2,2,1,2] : ℂ) + (Z [2,2,2,1] : ℂ) + (-1) * (Z [2,2,3] : ℂ) + (-1) * (Z [2,3,2] : ℂ) + (-1) * (Z [3,2,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [2,2])
    (s := [[2,1,2,2],[2,1,2,2],[2,2,1,2],[2,2,1,2],[2,2,2,1],[2,2,2,1]])
    (t := [[2,1,2,2],[2,2,1,2],[2,2,2,1],[2,2,3],[2,3,2],[3,2,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_27 : (Z [2,1,2,1,1] : ℂ) + (Z [2,2,1,1,1] : ℂ) + (-1) * (Z [2,2,1,2] : ℂ) + (-1) * (Z [2,2,2,1] : ℂ) + (-1) * (Z [2,3,1,1] : ℂ) + (-1) * (Z [3,2,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [2,1,1])
    (s := [[2,1,2,1,1],[2,1,2,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1]])
    (t := [[2,1,2,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,1,1],[2,2,1,2],[2,2,2,1],[2,3,1,1],[3,2,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_28 : (Z [2,1,1,3] : ℂ) + (Z [2,1,2,2] : ℂ) + (Z [2,1,3,1] : ℂ) + (-1) * (Z [2,1,4] : ℂ) + (-1) * (Z [2,2,3] : ℂ) + (-1) * (Z [3,1,3] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,3])
    (s := [[2,1,1,3],[2,1,1,3],[2,1,1,3],[2,1,2,2],[2,1,3,1],[2,1,3,1]])
    (t := [[2,1,1,3],[2,1,1,3],[2,1,3,1],[2,1,4],[2,2,3],[3,1,3]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_29 : (Z [2,1,1,2,1] : ℂ) + (Z [2,1,2,1,1] : ℂ) + (-1) * (Z [2,1,2,2] : ℂ) + (-1) * (Z [2,1,3,1] : ℂ) + (-1) * (Z [2,2,2,1] : ℂ) + (-1) * (Z [3,1,2,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,2,1])
    (s := [[2,1,1,2,1],[2,1,1,2,1],[2,1,1,2,1],[2,1,2,1,1],[2,1,2,1,1],[2,1,2,1,1]])
    (t := [[2,1,1,2,1],[2,1,1,2,1],[2,1,2,1,1],[2,1,2,1,1],[2,1,2,2],[2,1,3,1],[2,2,2,1],[3,1,2,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw7_30 : (Z [2,1,1,1,1,1] : ℂ) + (-1) * (Z [2,1,1,1,2] : ℂ) + (-1) * (Z [2,1,1,2,1] : ℂ) + (-1) * (Z [2,1,2,1,1] : ℂ) + (-1) * (Z [2,2,1,1,1] : ℂ) + (-1) * (Z [3,1,1,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,1,1,1])
    (s := [[2,1,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,1,1]])
    (t := [[2,1,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,1,1],[2,1,1,1,2],[2,1,1,2,1],[2,1,2,1,1],[2,2,1,1,1],[3,1,1,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem pivot_z2113 : (Z [2,1,1,3] : ℂ) + (Z [2,1,2,2] : ℂ) + (Z [2,1,3,1] : ℂ) + (-1) * (Z [2,1,4] : ℂ) + (-1) * (Z [3,1,3] : ℂ) = (Z [2,2,3] : ℂ) := by
  have e := raw7_28
  linear_combination e

private theorem pivot_z211111 : (Z [2,1,1,1,1,1] : ℂ) + (-1) * (Z [2,1,1,1,2] : ℂ) + (-1) * (Z [2,1,1,2,1] : ℂ) + (-1) * (Z [2,1,2,1,1] : ℂ) + (-1) * (Z [2,2,1,1,1] : ℂ) + (-1) * (Z [3,1,1,1,1] : ℂ) = 0 := by
  have e := raw7_30
  linear_combination e

private theorem pivot_z21112 : (Z [2,1,1,1,2] : ℂ) + (2) * (Z [2,1,1,2,1] : ℂ) + (3) * (Z [2,1,2,1,1] : ℂ) + (5) * (Z [2,2,1,1,1] : ℂ) + (10) * (Z [3,1,1,1,1] : ℂ) = (4/9) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (2/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw7_16
  rw [value_z2111] at e
  linear_combination e

private theorem pivot_z21121 : (Z [2,1,1,2,1] : ℂ) + (4) * (Z [2,1,2,1,1] : ℂ) + (10) * (Z [2,2,1,1,1] : ℂ) + (20) * (Z [3,1,1,1,1] : ℂ) = (2/5) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) := by
  have e := raw7_6
  rw [value_z21, value_z211] at e
  linear_combination e

private theorem pivot_z7 : (Z [2,5] : ℂ) + (Z [5,2] : ℂ) + (Z [7] : ℂ) = (4/9) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (2/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw7_0
  rw [value_z5] at e
  linear_combination e

private theorem pivot_z214 : (Z [2,1,4] : ℂ) + (Z [2,4,1] : ℂ) + (Z [2,5] : ℂ) + (Z [4,2,1] : ℂ) + (Z [6,1] : ℂ) = (2/5) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) := by
  have e := raw7_8
  rw [value_z21, value_z4] at e
  linear_combination e

private theorem pivot_z21211 : (Z [2,1,2,1,1] : ℂ) + (Z [2,2,1,1,1] : ℂ) + (-1) * (Z [2,2,1,2] : ℂ) + (-1) * (Z [2,2,2,1] : ℂ) + (-1) * (Z [2,3,1,1] : ℂ) + (-1) * (Z [3,2,1,1] : ℂ) = 0 := by
  have e := raw7_27
  linear_combination e

private theorem pivot_z2131 : (Z [2,1,3,1] : ℂ) + (Z [2,2,2,1] : ℂ) + (Z [2,3,1,1] : ℂ) + (-1) * (Z [2,3,2] : ℂ) + (-1) * (Z [2,4,1] : ℂ) + (-1) * (Z [3,3,1] : ℂ) = 0 := by
  have e := raw7_25
  linear_combination e

private theorem pivot_z22111 : (Z [2,2,1,1,1] : ℂ) + (Z [3,1,1,1,1] : ℂ) + (-1) * (Z [3,1,1,2] : ℂ) + (-1) * (Z [3,1,2,1] : ℂ) + (-1) * (Z [3,2,1,1] : ℂ) + (-1) * (Z [4,1,1,1] : ℂ) = 0 := by
  have e := raw7_24
  linear_combination e

private theorem pivot_z31111 : (-1) * (Z [2,1,2,2] : ℂ) + (-3) * (Z [2,2,1,2] : ℂ) + (-3) * (Z [2,2,2,1] : ℂ) + (-2) * (Z [2,3,1,1] : ℂ) + (-1) * (Z [2,3,2] : ℂ) + (-1) * (Z [2,4,1] : ℂ) + (-13) * (Z [3,1,1,1,1] : ℂ) + (-7) * (Z [3,1,1,2] : ℂ) + (-8) * (Z [3,1,2,1] : ℂ) + (-10) * (Z [3,2,1,1] : ℂ) + (-1) * (Z [3,3,1] : ℂ) + (-7) * (Z [4,1,1,1] : ℂ) = (-2/5) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) := by
  have e := raw7_29
  linear_combination e + (-1) * pivot_z21121 + (3) * pivot_z21211 + pivot_z2131 + (7) * pivot_z22111

private theorem pivot_z2122 : (Z [2,1,2,2] : ℂ) + (Z [2,2,1,2] : ℂ) + (Z [2,2,2,1] : ℂ) + (-1) * (Z [2,3,2] : ℂ) + (-1) * (Z [3,2,2] : ℂ) = (Z [2,2,3] : ℂ) := by
  have e := raw7_26
  linear_combination e

private theorem pivot_z3112 : (Z [2,3,1,1] : ℂ) + (Z [3,1,1,2] : ℂ) + (2) * (Z [3,1,2,1] : ℂ) + (5) * (Z [3,2,1,1] : ℂ) + (12) * (Z [4,1,1,1] : ℂ) = (-1/9) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (4/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw7_14
  rw [value_z311] at e
  linear_combination e

private theorem pivot_z4111 : (Z [2,3,1,1] : ℂ) + (Z [3,2,1,1] : ℂ) + (Z [4,1,1,1] : ℂ) + (-1) * (Z [4,1,2] : ℂ) + (-1) * (Z [4,2,1] : ℂ) + (-1) * (Z [5,1,1] : ℂ) = 0 := by
  have e := raw7_20
  linear_combination e

private theorem pivot_z2311 : (Z [2,2,1,2] : ℂ) + (4) * (Z [2,2,2,1] : ℂ) + (6) * (Z [2,3,1,1] : ℂ) + (4) * (Z [3,1,2,1] : ℂ) + (6) * (Z [3,2,1,1] : ℂ) = (5/9) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-11/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw7_15
  rw [value_z221] at e
  linear_combination e

private theorem pivot_z2212 : (Z [2,2,1,2] : ℂ) + (3) * (Z [2,2,2,1] : ℂ) + (Z [2,4,1] : ℂ) + (Z [4,2,1] : ℂ) = (5/9) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-11/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-1) * (Z [2,2,3] : ℂ) := by
  have e := raw7_9
  rw [value_z221] at e
  linear_combination e

private theorem pivot_z3121 : (Z [2,2,2,1] : ℂ) + (Z [3,1,2,1] : ℂ) + (Z [3,2,1,1] : ℂ) + (-1) * (Z [3,2,2] : ℂ) + (-1) * (Z [3,3,1] : ℂ) + (-1) * (Z [4,2,1] : ℂ) = 0 := by
  have e := raw7_22
  linear_combination e

private theorem pivot_z3211 : (7/2) * (Z [2,2,2,1] : ℂ) + (5/6) * (Z [2,4,1] : ℂ) + (-1) * (Z [3,1,3] : ℂ) + (13/3) * (Z [3,2,1,1] : ℂ) + (-28/3) * (Z [3,2,2] : ℂ) + (-25/3) * (Z [3,3,1] : ℂ) + (-13) * (Z [4,1,2] : ℂ) + (-39/2) * (Z [4,2,1] : ℂ) + (-12) * (Z [5,1,1] : ℂ) = (-4/9) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (7/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-5/6) * (Z [2,2,3] : ℂ) := by
  have e := raw7_23
  linear_combination e + (-1) * pivot_z3112 + (12) * pivot_z4111 + (-11/6) * pivot_z2311 + (5/6) * pivot_z2212 + (25/3) * pivot_z3121

private theorem pivot_z2221 : (-2) * (Z [2,2,2,1] : ℂ) + (3) * (Z [2,3,2] : ℂ) + (-1) * (Z [2,4,1] : ℂ) + (-1) * (Z [2,5] : ℂ) + (2) * (Z [3,2,2] : ℂ) + (Z [4,1,2] : ℂ) + (-1) * (Z [4,2,1] : ℂ) + (-1) * (Z [6,1] : ℂ) = (-2/5) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-2) * (Z [2,2,3] : ℂ) := by
  have e := raw7_10
  rw [value_z212] at e
  linear_combination e + (-1) * pivot_z214 + (-2) * pivot_z2122

private theorem pivot_z313 : (Z [3,1,3] : ℂ) + (2) * (Z [3,3,1] : ℂ) + (Z [3,4] : ℂ) + (Z [6,1] : ℂ) = (1/10) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) := by
  have e := raw7_4
  rw [value_z31] at e
  linear_combination e

private theorem pivot_z511 : (Z [2,4,1] : ℂ) + (2) * (Z [3,3,1] : ℂ) + (Z [4,1,2] : ℂ) + (5) * (Z [4,2,1] : ℂ) + (12) * (Z [5,1,1] : ℂ) = (-1/9) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (4/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw7_12
  rw [value_z41] at e
  linear_combination e

private theorem pivot_z241 : (Z [2,4,1] : ℂ) + (Z [4,1,2] : ℂ) + (Z [4,2,1] : ℂ) + (Z [4,3] : ℂ) + (Z [6,1] : ℂ) = (-1/9) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (4/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw7_7
  rw [value_z41] at e
  linear_combination e

private theorem pivot_z232 : (Z [2,3,2] : ℂ) + (Z [2,5] : ℂ) + (Z [4,3] : ℂ) = (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-2) * (Z [2,2,3] : ℂ) := by
  have e := raw7_3
  linear_combination e

private theorem pivot_z331 : (Z [3,2,2] : ℂ) + (-1) * (Z [3,3,1] : ℂ) + (-2) * (Z [3,4] : ℂ) + (-1) * (Z [4,3] : ℂ) + (-1) * (Z [6,1] : ℂ) = (-1/10) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-1) * (Z [2,2,3] : ℂ) := by
  have e := raw7_21
  linear_combination e + (-1) * pivot_z313

private theorem pivot_z412 : (-1) * (Z [2,5] : ℂ) + (Z [3,2,2] : ℂ) + (Z [4,1,2] : ℂ) + (Z [4,2,1] : ℂ) + (-2) * (Z [4,3] : ℂ) + (-1) * (Z [5,2] : ℂ) = (-1) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (2) * (Z [2,2,3] : ℂ) := by
  have e := raw7_19
  linear_combination e + (-1) * pivot_z232

private theorem pivot_z421 : (-1) * (Z [2,5] : ℂ) + (11/6) * (Z [3,2,2] : ℂ) + (-5/3) * (Z [3,4] : ℂ) + (2/3) * (Z [4,2,1] : ℂ) + (-15/4) * (Z [4,3] : ℂ) + (-2) * (Z [5,2] : ℂ) + (-11/4) * (Z [6,1] : ℂ) = (1/36) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-13/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (7/6) * (Z [2,2,3] : ℂ) := by
  have e := raw7_18
  linear_combination e + (-1/12) * pivot_z511 + (-11/12) * pivot_z241 + (5/6) * pivot_z331 + pivot_z412

private theorem pivot_z322 : (-1) * (Z [2,5] : ℂ) + (2) * (Z [3,2,2] : ℂ) + (Z [3,4] : ℂ) + (-1) * (Z [4,3] : ℂ) + (Z [5,2] : ℂ) = (5/9) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-20/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (2) * (Z [2,2,3] : ℂ) := by
  have e := raw7_2
  rw [value_z32] at e
  linear_combination e + (-1) * pivot_z232

private theorem pivot_z25 : (-1) * (Z [2,5] : ℂ) + (Z [3,4] : ℂ) + (Z [4,3] : ℂ) + (-1) * (Z [5,2] : ℂ) = (-2/45) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-2/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw7_1
  rw [value_z4] at e
  linear_combination e + (-1) * pivot_z7

private theorem pivot_z61 : (3) * (Z [3,4] : ℂ) + (3) * (Z [4,3] : ℂ) + (Z [6,1] : ℂ) = (16/45) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-2/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw7_17
  linear_combination e + pivot_z7 + (2) * pivot_z25

private theorem pivot_z52 : (9) * (Z [3,4] : ℂ) + (26) * (Z [4,3] : ℂ) + (-1) * (Z [5,2] : ℂ) = (34/45) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (34/9) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-16) * (Z [2,2,3] : ℂ) := by
  have e := raw7_13
  rw [value_z32] at e
  linear_combination e + (-1) * pivot_z232 + (4) * pivot_z331 + (-6) * pivot_z412 + (-1) * pivot_z322 + (6) * pivot_z25 + (4) * pivot_z61

private theorem pivot_z34 : (9) * (Z [3,4] : ℂ) + (78) * (Z [4,3] : ℂ) = (-2/15) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (52/3) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-64) * (Z [2,2,3] : ℂ) := by
  have e := raw7_11
  rw [value_z5] at e
  linear_combination e + pivot_z25 + (-10) * pivot_z61 + (4) * pivot_z52

private theorem pivot_z43 : (-194/3) * (Z [4,3] : ℂ) = (176/135) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-472/27) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (544/9) * (Z [2,2,3] : ℂ) := by
  have e := raw7_5
  rw [value_z4] at e
  linear_combination e + (-20) * pivot_z61 + (10) * pivot_z52 + (-31/9) * pivot_z34

theorem value_z43 : (Z [4,3] : ℂ) = (-88/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (236/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-272/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z43
  linear_combination (-3/194) * e

theorem value_z34 : (Z [3,4] : ℂ) = (698/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-364/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (96/97) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z34
  rw [value_z43] at e
  linear_combination (1/9) * e

theorem value_z52 : (Z [5,2] : ℂ) = (232/1455) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-146/291) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (176/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z52
  rw [value_z34, value_z43] at e
  linear_combination (-1) * e

theorem value_z61 : (Z [6,1] : ℂ) = (-278/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (190/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-16/97) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z61
  rw [value_z34, value_z43] at e
  linear_combination e

theorem value_z25 : (Z [2,5] : ℂ) = (12/485) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (56/97) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-160/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z25
  rw [value_z34, value_z43, value_z52] at e
  linear_combination (-1) * e

theorem value_z322 : (Z [3,2,2] : ℂ) = (1051/8730) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-199/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-157/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z322
  rw [value_z25, value_z34, value_z43, value_z52] at e
  linear_combination (1/2) * e

theorem value_z421 : (Z [4,2,1] : ℂ) = (218/873) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-701/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (221/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z421
  rw [value_z25, value_z322, value_z34, value_z43, value_z52, value_z61] at e
  linear_combination (3/2) * e

theorem value_z412 : (Z [4,1,2] : ℂ) = (-395/1746) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (565/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-10/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z412
  rw [value_z25, value_z322, value_z421, value_z43, value_z52] at e
  linear_combination e

theorem value_z331 : (Z [3,3,1] : ℂ) = (-68/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (103/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-122/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z331
  rw [value_z322, value_z34, value_z43, value_z61] at e
  linear_combination (-1) * e

theorem value_z232 : (Z [2,3,2] : ℂ) = (-4/873) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (133/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-50/97) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z232
  rw [value_z25, value_z43] at e
  linear_combination e

theorem value_z241 : (Z [2,4,1] : ℂ) = (-443/8730) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (98/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (109/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z241
  rw [value_z412, value_z421, value_z43, value_z61] at e
  linear_combination e

theorem value_z511 : (Z [5,1,1] : ℂ) = (-17/194) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (28/97) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-80/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z511
  rw [value_z241, value_z331, value_z412, value_z421] at e
  linear_combination (1/12) * e

theorem value_z313 : (Z [3,1,3] : ℂ) = (61/1746) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-32/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (4/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z313
  rw [value_z331, value_z34, value_z61] at e
  linear_combination e

theorem value_z2221 : (Z [2,2,2,1] : ℂ) = (1051/8730) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-199/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-157/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z2221
  rw [value_z232, value_z241, value_z25, value_z322, value_z412, value_z421, value_z61] at e
  linear_combination (-1/2) * e

theorem value_z3211 : (Z [3,2,1,1] : ℂ) = (218/873) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-701/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (221/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z3211
  rw [value_z2221, value_z241, value_z313, value_z322, value_z331, value_z412, value_z421, value_z511] at e
  linear_combination (3/13) * e

theorem value_z3121 : (Z [3,1,2,1] : ℂ) = (-68/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (103/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-122/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z3121
  rw [value_z2221, value_z3211, value_z322, value_z331, value_z421] at e
  linear_combination e

theorem value_z2212 : (Z [2,2,1,2] : ℂ) = (-4/873) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (133/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-50/97) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z2212
  rw [value_z2221, value_z241, value_z421] at e
  linear_combination e

theorem value_z2311 : (Z [2,3,1,1] : ℂ) = (-395/1746) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (565/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-10/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z2311
  rw [value_z2212, value_z2221, value_z3121, value_z3211] at e
  linear_combination (1/6) * e

theorem value_z4111 : (Z [4,1,1,1] : ℂ) = (-17/194) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (28/97) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-80/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z4111
  rw [value_z2311, value_z3211, value_z412, value_z421, value_z511] at e
  linear_combination e

theorem value_z3112 : (Z [3,1,1,2] : ℂ) = (-443/8730) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (98/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (109/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z3112
  rw [value_z2311, value_z3121, value_z3211, value_z4111] at e
  linear_combination e

theorem value_z2122 : (Z [2,1,2,2] : ℂ) = (Z [2,2,3] : ℂ) := by
  have e := pivot_z2122
  rw [value_z2212, value_z2221, value_z232, value_z322] at e
  linear_combination e

theorem value_z31111 : (Z [3,1,1,1,1] : ℂ) = (-278/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (190/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-16/97) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z31111
  rw [value_z2122, value_z2212, value_z2221, value_z2311, value_z232, value_z241, value_z3112, value_z3121, value_z3211, value_z331, value_z4111] at e
  linear_combination (-1/13) * e

theorem value_z22111 : (Z [2,2,1,1,1] : ℂ) = (232/1455) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-146/291) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (176/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z22111
  rw [value_z31111, value_z3112, value_z3121, value_z3211, value_z4111] at e
  linear_combination e

theorem value_z2131 : (Z [2,1,3,1] : ℂ) = (61/1746) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-32/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (4/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z2131
  rw [value_z2221, value_z2311, value_z232, value_z241, value_z331] at e
  linear_combination e

theorem value_z21211 : (Z [2,1,2,1,1] : ℂ) = (-88/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (236/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-272/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z21211
  rw [value_z22111, value_z2212, value_z2221, value_z2311, value_z3211] at e
  linear_combination e

theorem value_z214 : (Z [2,1,4] : ℂ) = (419/1746) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-91/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-122/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z214
  rw [value_z241, value_z25, value_z421, value_z61] at e
  linear_combination e

theorem value_z7 : (Z [7] : ℂ) = (1136/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (128/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-16/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z7
  rw [value_z25, value_z52] at e
  linear_combination e

theorem value_z21121 : (Z [2,1,1,2,1] : ℂ) = (698/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-364/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (96/97) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z21121
  rw [value_z21211, value_z22111, value_z31111] at e
  linear_combination e

theorem value_z21112 : (Z [2,1,1,1,2] : ℂ) = (12/485) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (56/97) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-160/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z21112
  rw [value_z21121, value_z21211, value_z22111, value_z31111] at e
  linear_combination e

theorem value_z211111 : (Z [2,1,1,1,1,1] : ℂ) = (1136/4365) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (128/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-16/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z211111
  rw [value_z21112, value_z21121, value_z21211, value_z22111, value_z31111] at e
  linear_combination e

theorem value_z2113 : (Z [2,1,1,3] : ℂ) = (419/1746) * (Z [2] : ℂ)^2 * (Z [3] : ℂ) + (-91/873) * (Z [2] : ℂ) * (Z [2,3] : ℂ) + (-122/291) * (Z [2,2,3] : ℂ) := by
  have e := pivot_z2113
  rw [value_z2122, value_z2131, value_z214, value_z313] at e
  linear_combination e

end PeriodFactor.Harmonic.Table
