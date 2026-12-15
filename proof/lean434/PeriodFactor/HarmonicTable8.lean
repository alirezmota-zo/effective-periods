import PeriodFactor.HarmonicTable7

/-! Exact reductions for weight 8. The list computations use definitional equality.
Each elimination step and each solved formula is checked in the field ℂ. -/
noncomputable section
namespace PeriodFactor.Harmonic.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem raw8_0 : (2) * (Z [4,4] : ℂ) + (Z [8] : ℂ) = (Z [4] : ℂ) * (Z [4] : ℂ) := by
  have e := stuff_numeric (u := [4]) (v := [4])
    (l := [[4,4],[4,4],[8]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_1 : (Z [2,6] : ℂ) + (Z [6,2] : ℂ) + (Z [8] : ℂ) = (Z [2] : ℂ) * (Z [6] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [6])
    (l := [[2,6],[6,2],[8]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_2 : (Z [3,5] : ℂ) + (Z [5,3] : ℂ) + (Z [8] : ℂ) = (Z [3] : ℂ) * (Z [5] : ℂ) := by
  have e := stuff_numeric (u := [3]) (v := [5])
    (l := [[3,5],[5,3],[8]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_3 : (Z [2,4,2] : ℂ) + (2) * (Z [4,2,2] : ℂ) + (Z [4,4] : ℂ) + (Z [6,2] : ℂ) = (Z [2] : ℂ) * (Z [4,2] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [4,2])
    (l := [[2,4,2],[4,2,2],[4,2,2],[4,4],[6,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_4 : (2) * (Z [2,2,4] : ℂ) + (Z [2,4,2] : ℂ) + (Z [2,6] : ℂ) + (Z [4,4] : ℂ) = (Z [2] : ℂ) * (Z [2,4] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2,4])
    (l := [[2,2,4],[2,2,4],[2,4,2],[2,6],[4,4]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_5 : (2) * (Z [3,3,2] : ℂ) + (Z [3,2,3] : ℂ) + (Z [3,5] : ℂ) + (Z [6,2] : ℂ) = (Z [3] : ℂ) * (Z [3,2] : ℂ) := by
  have e := stuff_numeric (u := [3]) (v := [3,2])
    (l := [[3,3,2],[3,3,2],[3,2,3],[3,5],[6,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_6 : (Z [3,2,3] : ℂ) + (2) * (Z [2,3,3] : ℂ) + (Z [2,6] : ℂ) + (Z [5,3] : ℂ) = (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := stuff_numeric (u := [3]) (v := [2,3])
    (l := [[3,2,3],[2,3,3],[2,3,3],[2,6],[5,3]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_7 : (4) * (Z [2,2,2,2] : ℂ) + (Z [2,2,4] : ℂ) + (Z [2,4,2] : ℂ) + (Z [4,2,2] : ℂ) = (Z [2] : ℂ) * (Z [2,2,2] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2,2,2])
    (l := [[2,2,2,2],[2,2,2,2],[2,2,2,2],[2,2,2,2],[2,2,4],[2,4,2],[4,2,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_8 : (2) * (Z [4,4] : ℂ) + (8) * (Z [5,3] : ℂ) + (20) * (Z [6,2] : ℂ) + (40) * (Z [7,1] : ℂ) = (Z [4] : ℂ) * (Z [4] : ℂ) := by
  have e := shuf_numeric (u := [4]) (v := [4])
    (l := [[4,4],[5,3],[6,2],[7,1],[7,1],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[7,1],[7,1],[6,2],[5,3],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[7,1],[7,1],[6,2],[5,3],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[7,1],[7,1],[6,2],[5,3],[7,1],[7,1],[6,2],[5,3],[4,4]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_9 : (2) * (Z [2,1,1,2,1,1] : ℂ) + (8) * (Z [2,1,2,1,1,1] : ℂ) + (20) * (Z [2,2,1,1,1,1] : ℂ) + (40) * (Z [3,1,1,1,1,1] : ℂ) = (Z [2,1,1] : ℂ) * (Z [2,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2,1,1]) (v := [2,1,1])
    (l := [[2,1,1,2,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,1,2,1,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_10 : (Z [2,5,1] : ℂ) + (Z [5,2,1] : ℂ) + (Z [5,1,2] : ℂ) + (Z [5,3] : ℂ) + (Z [7,1] : ℂ) = (Z [2] : ℂ) * (Z [5,1] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [5,1])
    (l := [[2,5,1],[5,2,1],[5,1,2],[5,3],[7,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_11 : (Z [3,4,1] : ℂ) + (Z [4,3,1] : ℂ) + (Z [4,1,3] : ℂ) + (Z [4,4] : ℂ) + (Z [7,1] : ℂ) = (Z [3] : ℂ) * (Z [4,1] : ℂ) := by
  have e := stuff_numeric (u := [3]) (v := [4,1])
    (l := [[3,4,1],[4,3,1],[4,1,3],[4,4],[7,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_12 : (Z [2,1,5] : ℂ) + (Z [2,5,1] : ℂ) + (Z [2,6] : ℂ) + (Z [5,2,1] : ℂ) + (Z [7,1] : ℂ) = (Z [2,1] : ℂ) * (Z [5] : ℂ) := by
  have e := stuff_numeric (u := [2,1]) (v := [5])
    (l := [[2,1,5],[2,5,1],[2,6],[5,2,1],[7,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_13 : (Z [3,1,4] : ℂ) + (Z [3,4,1] : ℂ) + (Z [3,5] : ℂ) + (Z [4,3,1] : ℂ) + (Z [7,1] : ℂ) = (Z [3,1] : ℂ) * (Z [4] : ℂ) := by
  have e := stuff_numeric (u := [3,1]) (v := [4])
    (l := [[3,1,4],[3,4,1],[3,5],[4,3,1],[7,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_14 : (Z [3,5] : ℂ) + (3) * (Z [4,4] : ℂ) + (7) * (Z [5,3] : ℂ) + (15) * (Z [6,2] : ℂ) + (30) * (Z [7,1] : ℂ) = (Z [3] : ℂ) * (Z [5] : ℂ) := by
  have e := shuf_numeric (u := [3]) (v := [5])
    (l := [[3,5],[4,4],[5,3],[6,2],[7,1],[7,1],[4,4],[5,3],[6,2],[7,1],[7,1],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[4,4],[5,3],[6,2],[7,1],[7,1],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2],[7,1],[7,1],[6,2],[5,3]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_15 : (7) * (Z [2,1,2,1,1,1] : ℂ) + (15) * (Z [2,2,1,1,1,1] : ℂ) + (30) * (Z [3,1,1,1,1,1] : ℂ) + (3) * (Z [2,1,1,2,1,1] : ℂ) + (Z [2,1,1,1,2,1] : ℂ) = (Z [2,1] : ℂ) * (Z [2,1,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2,1]) (v := [2,1,1,1])
    (l := [[2,1,2,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,1,2,1,1],[2,1,1,2,1,1],[2,1,1,2,1,1],[2,1,1,1,2,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_16 : (Z [2,3,2,1] : ℂ) + (2) * (Z [3,2,2,1] : ℂ) + (Z [3,2,1,2] : ℂ) + (Z [3,2,3] : ℂ) + (Z [3,4,1] : ℂ) + (Z [5,2,1] : ℂ) = (Z [2] : ℂ) * (Z [3,2,1] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [3,2,1])
    (l := [[2,3,2,1],[3,2,2,1],[3,2,2,1],[3,2,1,2],[3,2,3],[3,4,1],[5,2,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_17 : (Z [2,3,1,2] : ℂ) + (Z [3,2,1,2] : ℂ) + (2) * (Z [3,1,2,2] : ℂ) + (Z [3,1,4] : ℂ) + (Z [3,3,2] : ℂ) + (Z [5,1,2] : ℂ) = (Z [2] : ℂ) * (Z [3,1,2] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [3,1,2])
    (l := [[2,3,1,2],[3,2,1,2],[3,1,2,2],[3,1,2,2],[3,1,4],[3,3,2],[5,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_18 : (2) * (Z [2,2,3,1] : ℂ) + (Z [2,3,2,1] : ℂ) + (Z [2,3,1,2] : ℂ) + (Z [2,3,3] : ℂ) + (Z [2,5,1] : ℂ) + (Z [4,3,1] : ℂ) = (Z [2] : ℂ) * (Z [2,3,1] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2,3,1])
    (l := [[2,2,3,1],[2,2,3,1],[2,3,2,1],[2,3,1,2],[2,3,3],[2,5,1],[4,3,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_19 : (2) * (Z [2,2,1,3] : ℂ) + (Z [2,1,2,3] : ℂ) + (Z [2,1,3,2] : ℂ) + (Z [2,1,5] : ℂ) + (Z [2,3,3] : ℂ) + (Z [4,1,3] : ℂ) = (Z [2] : ℂ) * (Z [2,1,3] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2,1,3])
    (l := [[2,2,1,3],[2,2,1,3],[2,1,2,3],[2,1,3,2],[2,1,5],[2,3,3],[4,1,3]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_20 : (2) * (Z [3,3,1,1] : ℂ) + (Z [3,1,3,1] : ℂ) + (Z [3,1,1,3] : ℂ) + (Z [3,1,4] : ℂ) + (Z [3,4,1] : ℂ) + (Z [6,1,1] : ℂ) = (Z [3] : ℂ) * (Z [3,1,1] : ℂ) := by
  have e := stuff_numeric (u := [3]) (v := [3,1,1])
    (l := [[3,3,1,1],[3,3,1,1],[3,1,3,1],[3,1,1,3],[3,1,4],[3,4,1],[6,1,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_21 : (2) * (Z [3,1,3,1] : ℂ) + (4) * (Z [3,3,1,1] : ℂ) + (2) * (Z [3,3,2] : ℂ) + (2) * (Z [3,4,1] : ℂ) + (2) * (Z [6,1,1] : ℂ) + (Z [6,2] : ℂ) = (Z [3,1] : ℂ) * (Z [3,1] : ℂ) := by
  have e := stuff_numeric (u := [3,1]) (v := [3,1])
    (l := [[3,1,3,1],[3,3,1,1],[3,3,1,1],[3,3,2],[3,4,1],[3,3,1,1],[3,3,1,1],[3,3,2],[3,1,3,1],[3,4,1],[6,1,1],[6,1,1],[6,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_22 : (Z [2,6] : ℂ) + (2) * (Z [3,5] : ℂ) + (3) * (Z [4,4] : ℂ) + (4) * (Z [5,3] : ℂ) + (6) * (Z [6,2] : ℂ) + (12) * (Z [7,1] : ℂ) = (Z [2] : ℂ) * (Z [6] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [6])
    (l := [[2,6],[3,5],[4,4],[5,3],[6,2],[7,1],[7,1],[3,5],[4,4],[5,3],[6,2],[7,1],[7,1],[4,4],[5,3],[6,2],[7,1],[7,1],[5,3],[6,2],[7,1],[7,1],[6,2],[7,1],[7,1],[7,1],[7,1],[6,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_23 : (Z [2,5,1] : ℂ) + (2) * (Z [3,4,1] : ℂ) + (3) * (Z [4,3,1] : ℂ) + (6) * (Z [5,2,1] : ℂ) + (15) * (Z [6,1,1] : ℂ) + (Z [5,1,2] : ℂ) = (Z [2] : ℂ) * (Z [5,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [5,1])
    (l := [[2,5,1],[3,4,1],[4,3,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[3,4,1],[4,3,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[4,3,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[6,1,1],[5,2,1],[5,2,1],[5,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_24 : (Z [2,4,2] : ℂ) + (2) * (Z [3,3,2] : ℂ) + (5) * (Z [4,2,2] : ℂ) + (8) * (Z [5,1,2] : ℂ) + (8) * (Z [5,2,1] : ℂ) + (4) * (Z [4,3,1] : ℂ) = (Z [2] : ℂ) * (Z [4,2] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [4,2])
    (l := [[2,4,2],[3,3,2],[4,2,2],[5,1,2],[5,1,2],[5,2,1],[5,2,1],[3,3,2],[4,2,2],[5,1,2],[5,1,2],[5,2,1],[5,2,1],[4,2,2],[5,1,2],[5,1,2],[5,2,1],[5,2,1],[5,1,2],[5,1,2],[5,2,1],[5,2,1],[4,2,2],[4,3,1],[4,3,1],[4,3,1],[4,3,1],[4,2,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_25 : (Z [2,4,1,1] : ℂ) + (2) * (Z [3,3,1,1] : ℂ) + (6) * (Z [4,2,1,1] : ℂ) + (16) * (Z [5,1,1,1] : ℂ) + (2) * (Z [4,1,2,1] : ℂ) + (Z [4,1,1,2] : ℂ) = (Z [2] : ℂ) * (Z [4,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [4,1,1])
    (l := [[2,4,1,1],[3,3,1,1],[4,2,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[3,3,1,1],[4,2,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[4,2,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[4,1,2,1],[4,1,2,1],[4,1,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_26 : (Z [2,3,2,1] : ℂ) + (5) * (Z [3,2,2,1] : ℂ) + (6) * (Z [4,1,2,1] : ℂ) + (9) * (Z [4,2,1,1] : ℂ) + (6) * (Z [3,3,1,1] : ℂ) + (Z [3,2,1,2] : ℂ) = (Z [2] : ℂ) * (Z [3,2,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [3,2,1])
    (l := [[2,3,2,1],[3,2,2,1],[4,1,2,1],[4,1,2,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[3,2,2,1],[4,1,2,1],[4,1,2,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[4,1,2,1],[4,1,2,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[3,2,2,1],[3,3,1,1],[3,3,1,1],[3,3,1,1],[3,3,1,1],[3,3,1,1],[3,3,1,1],[3,2,2,1],[3,2,2,1],[3,2,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_27 : (Z [2,3,1,1,1] : ℂ) + (6) * (Z [3,2,1,1,1] : ℂ) + (15) * (Z [4,1,1,1,1] : ℂ) + (3) * (Z [3,1,2,1,1] : ℂ) + (2) * (Z [3,1,1,2,1] : ℂ) + (Z [3,1,1,1,2] : ℂ) = (Z [2] : ℂ) * (Z [3,1,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [3,1,1,1])
    (l := [[2,3,1,1,1],[3,2,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[3,2,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,1,2,1,1],[3,1,2,1,1],[3,1,2,1,1],[3,1,1,2,1],[3,1,1,2,1],[3,1,1,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_28 : (5) * (Z [2,2,2,1,1] : ℂ) + (4) * (Z [3,1,2,1,1] : ℂ) + (8) * (Z [3,2,1,1,1] : ℂ) + (8) * (Z [2,3,1,1,1] : ℂ) + (2) * (Z [2,2,1,2,1] : ℂ) + (Z [2,2,1,1,2] : ℂ) = (Z [2] : ℂ) * (Z [2,2,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [2,2,1,1])
    (l := [[2,2,2,1,1],[3,1,2,1,1],[3,1,2,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,1,2,1,1],[3,1,2,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,1,1],[2,2,2,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,2,2,1,1],[2,2,2,1,1],[2,2,2,1,1],[2,2,1,2,1],[2,2,1,2,1],[2,2,1,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_29 : (6) * (Z [2,2,1,1,1,1] : ℂ) + (12) * (Z [3,1,1,1,1,1] : ℂ) + (4) * (Z [2,1,2,1,1,1] : ℂ) + (3) * (Z [2,1,1,2,1,1] : ℂ) + (2) * (Z [2,1,1,1,2,1] : ℂ) + (Z [2,1,1,1,1,2] : ℂ) = (Z [2] : ℂ) * (Z [2,1,1,1,1] : ℂ) := by
  have e := shuf_numeric (u := [2]) (v := [2,1,1,1,1])
    (l := [[2,2,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,1,2,1,1],[2,1,1,2,1,1],[2,1,1,2,1,1],[2,1,1,1,2,1],[2,1,1,1,2,1],[2,1,1,1,1,2]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_30 : (2) * (Z [3,1,3,1] : ℂ) + (2) * (Z [3,2,2,1] : ℂ) + (6) * (Z [3,3,1,1] : ℂ) + (6) * (Z [4,1,2,1] : ℂ) + (18) * (Z [4,2,1,1] : ℂ) + (36) * (Z [5,1,1,1] : ℂ) = (Z [3,1] : ℂ) * (Z [3,1] : ℂ) := by
  have e := shuf_numeric (u := [3,1]) (v := [3,1])
    (l := [[3,1,3,1],[3,2,2,1],[3,3,1,1],[3,3,1,1],[3,3,1,1],[4,1,2,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[4,1,2,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[4,1,2,1],[4,1,2,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[4,1,2,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[4,2,1,1],[4,2,1,1],[4,2,1,1],[4,1,2,1],[3,3,1,1],[3,3,1,1],[3,3,1,1],[3,2,2,1],[3,1,3,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_31 : (Z [2,5,1] : ℂ) + (Z [3,4,1] : ℂ) + (Z [4,3,1] : ℂ) + (Z [5,2,1] : ℂ) + (Z [6,1,1] : ℂ) + (-1) * (Z [6,2] : ℂ) + (-1) * (Z [7,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 6) (w := [1])
    (s := [[2,5,1],[3,4,1],[4,3,1],[5,2,1],[6,1,1],[6,1,1],[6,1,1]])
    (t := [[6,1,1],[6,1,1],[6,2],[7,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_32 : (Z [2,4,2] : ℂ) + (Z [3,3,2] : ℂ) + (Z [4,2,2] : ℂ) + (Z [5,1,2] : ℂ) + (Z [5,2,1] : ℂ) + (-1) * (Z [5,3] : ℂ) + (-1) * (Z [6,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 5) (w := [2])
    (s := [[2,4,2],[3,3,2],[4,2,2],[5,1,2],[5,1,2],[5,2,1],[5,2,1]])
    (t := [[5,1,2],[5,2,1],[5,3],[6,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_33 : (Z [2,4,1,1] : ℂ) + (Z [3,3,1,1] : ℂ) + (Z [4,2,1,1] : ℂ) + (Z [5,1,1,1] : ℂ) + (-1) * (Z [5,1,2] : ℂ) + (-1) * (Z [5,2,1] : ℂ) + (-1) * (Z [6,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 5) (w := [1,1])
    (s := [[2,4,1,1],[3,3,1,1],[4,2,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,1,1]])
    (t := [[5,1,1,1],[5,1,1,1],[5,1,1,1],[5,1,2],[5,2,1],[6,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_34 : (Z [2,3,3] : ℂ) + (Z [3,2,3] : ℂ) + (Z [4,1,3] : ℂ) + (Z [4,2,2] : ℂ) + (Z [4,3,1] : ℂ) + (-1) * (Z [4,4] : ℂ) + (-1) * (Z [5,3] : ℂ) = 0 := by
  have e := reg_numeric (a := 4) (w := [3])
    (s := [[2,3,3],[3,2,3],[4,1,3],[4,1,3],[4,2,2],[4,3,1],[4,3,1]])
    (t := [[4,1,3],[4,3,1],[4,4],[5,3]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_35 : (Z [2,3,2,1] : ℂ) + (Z [3,2,2,1] : ℂ) + (Z [4,1,2,1] : ℂ) + (Z [4,2,1,1] : ℂ) + (-1) * (Z [4,2,2] : ℂ) + (-1) * (Z [4,3,1] : ℂ) + (-1) * (Z [5,2,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 4) (w := [2,1])
    (s := [[2,3,2,1],[3,2,2,1],[4,1,2,1],[4,1,2,1],[4,2,1,1],[4,2,1,1],[4,2,1,1]])
    (t := [[4,1,2,1],[4,2,1,1],[4,2,1,1],[4,2,2],[4,3,1],[5,2,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_36 : (Z [2,3,1,2] : ℂ) + (Z [3,2,1,2] : ℂ) + (Z [4,1,1,2] : ℂ) + (Z [4,1,2,1] : ℂ) + (-1) * (Z [4,1,3] : ℂ) + (-1) * (Z [4,2,2] : ℂ) + (-1) * (Z [5,1,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 4) (w := [1,2])
    (s := [[2,3,1,2],[3,2,1,2],[4,1,1,2],[4,1,1,2],[4,1,1,2],[4,1,2,1],[4,1,2,1]])
    (t := [[4,1,1,2],[4,1,1,2],[4,1,2,1],[4,1,3],[4,2,2],[5,1,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_37 : (Z [2,3,1,1,1] : ℂ) + (Z [3,2,1,1,1] : ℂ) + (Z [4,1,1,1,1] : ℂ) + (-1) * (Z [4,1,1,2] : ℂ) + (-1) * (Z [4,1,2,1] : ℂ) + (-1) * (Z [4,2,1,1] : ℂ) + (-1) * (Z [5,1,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 4) (w := [1,1,1])
    (s := [[2,3,1,1,1],[3,2,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1]])
    (t := [[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,1,1],[4,1,1,2],[4,1,2,1],[4,2,1,1],[5,1,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_38 : (Z [2,2,4] : ℂ) + (Z [3,1,4] : ℂ) + (Z [3,2,3] : ℂ) + (Z [3,3,2] : ℂ) + (Z [3,4,1] : ℂ) + (-1) * (Z [3,5] : ℂ) + (-1) * (Z [4,4] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [4])
    (s := [[2,2,4],[3,1,4],[3,1,4],[3,2,3],[3,3,2],[3,4,1],[3,4,1]])
    (t := [[3,1,4],[3,4,1],[3,5],[4,4]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_39 : (Z [2,2,3,1] : ℂ) + (Z [3,1,3,1] : ℂ) + (Z [3,2,2,1] : ℂ) + (Z [3,3,1,1] : ℂ) + (-1) * (Z [3,3,2] : ℂ) + (-1) * (Z [3,4,1] : ℂ) + (-1) * (Z [4,3,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [3,1])
    (s := [[2,2,3,1],[3,1,3,1],[3,1,3,1],[3,2,2,1],[3,3,1,1],[3,3,1,1],[3,3,1,1]])
    (t := [[3,1,3,1],[3,3,1,1],[3,3,1,1],[3,3,2],[3,4,1],[4,3,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_40 : (Z [2,2,2,2] : ℂ) + (Z [3,1,2,2] : ℂ) + (Z [3,2,1,2] : ℂ) + (Z [3,2,2,1] : ℂ) + (-1) * (Z [3,2,3] : ℂ) + (-1) * (Z [3,3,2] : ℂ) + (-1) * (Z [4,2,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [2,2])
    (s := [[2,2,2,2],[3,1,2,2],[3,1,2,2],[3,2,1,2],[3,2,1,2],[3,2,2,1],[3,2,2,1]])
    (t := [[3,1,2,2],[3,2,1,2],[3,2,2,1],[3,2,3],[3,3,2],[4,2,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_41 : (Z [2,2,2,1,1] : ℂ) + (Z [3,1,2,1,1] : ℂ) + (Z [3,2,1,1,1] : ℂ) + (-1) * (Z [3,2,1,2] : ℂ) + (-1) * (Z [3,2,2,1] : ℂ) + (-1) * (Z [3,3,1,1] : ℂ) + (-1) * (Z [4,2,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [2,1,1])
    (s := [[2,2,2,1,1],[3,1,2,1,1],[3,1,2,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,1,1]])
    (t := [[3,1,2,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,1,1],[3,2,1,2],[3,2,2,1],[3,3,1,1],[4,2,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_42 : (Z [2,2,1,3] : ℂ) + (Z [3,1,1,3] : ℂ) + (Z [3,1,2,2] : ℂ) + (Z [3,1,3,1] : ℂ) + (-1) * (Z [3,1,4] : ℂ) + (-1) * (Z [3,2,3] : ℂ) + (-1) * (Z [4,1,3] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [1,3])
    (s := [[2,2,1,3],[3,1,1,3],[3,1,1,3],[3,1,1,3],[3,1,2,2],[3,1,3,1],[3,1,3,1]])
    (t := [[3,1,1,3],[3,1,1,3],[3,1,3,1],[3,1,4],[3,2,3],[4,1,3]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_43 : (Z [2,2,1,2,1] : ℂ) + (Z [3,1,1,2,1] : ℂ) + (Z [3,1,2,1,1] : ℂ) + (-1) * (Z [3,1,2,2] : ℂ) + (-1) * (Z [3,1,3,1] : ℂ) + (-1) * (Z [3,2,2,1] : ℂ) + (-1) * (Z [4,1,2,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [1,2,1])
    (s := [[2,2,1,2,1],[3,1,1,2,1],[3,1,1,2,1],[3,1,1,2,1],[3,1,2,1,1],[3,1,2,1,1],[3,1,2,1,1]])
    (t := [[3,1,1,2,1],[3,1,1,2,1],[3,1,2,1,1],[3,1,2,1,1],[3,1,2,2],[3,1,3,1],[3,2,2,1],[4,1,2,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_44 : (Z [2,2,1,1,2] : ℂ) + (Z [3,1,1,1,2] : ℂ) + (Z [3,1,1,2,1] : ℂ) + (-1) * (Z [3,1,1,3] : ℂ) + (-1) * (Z [3,1,2,2] : ℂ) + (-1) * (Z [3,2,1,2] : ℂ) + (-1) * (Z [4,1,1,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [1,1,2])
    (s := [[2,2,1,1,2],[3,1,1,1,2],[3,1,1,1,2],[3,1,1,1,2],[3,1,1,1,2],[3,1,1,2,1],[3,1,1,2,1]])
    (t := [[3,1,1,1,2],[3,1,1,1,2],[3,1,1,1,2],[3,1,1,2,1],[3,1,1,3],[3,1,2,2],[3,2,1,2],[4,1,1,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_45 : (Z [2,2,1,1,1,1] : ℂ) + (Z [3,1,1,1,1,1] : ℂ) + (-1) * (Z [3,1,1,1,2] : ℂ) + (-1) * (Z [3,1,1,2,1] : ℂ) + (-1) * (Z [3,1,2,1,1] : ℂ) + (-1) * (Z [3,2,1,1,1] : ℂ) + (-1) * (Z [4,1,1,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 3) (w := [1,1,1,1])
    (s := [[2,2,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1]])
    (t := [[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,1,1],[3,1,1,1,2],[3,1,1,2,1],[3,1,2,1,1],[3,2,1,1,1],[4,1,1,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_46 : (Z [2,1,4,1] : ℂ) + (Z [2,2,3,1] : ℂ) + (Z [2,3,2,1] : ℂ) + (Z [2,4,1,1] : ℂ) + (-1) * (Z [2,4,2] : ℂ) + (-1) * (Z [2,5,1] : ℂ) + (-1) * (Z [3,4,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [4,1])
    (s := [[2,1,4,1],[2,1,4,1],[2,2,3,1],[2,3,2,1],[2,4,1,1],[2,4,1,1],[2,4,1,1]])
    (t := [[2,1,4,1],[2,4,1,1],[2,4,1,1],[2,4,2],[2,5,1],[3,4,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_47 : (Z [2,1,3,2] : ℂ) + (Z [2,2,2,2] : ℂ) + (Z [2,3,1,2] : ℂ) + (Z [2,3,2,1] : ℂ) + (-1) * (Z [2,3,3] : ℂ) + (-1) * (Z [2,4,2] : ℂ) + (-1) * (Z [3,3,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [3,2])
    (s := [[2,1,3,2],[2,1,3,2],[2,2,2,2],[2,3,1,2],[2,3,1,2],[2,3,2,1],[2,3,2,1]])
    (t := [[2,1,3,2],[2,3,1,2],[2,3,2,1],[2,3,3],[2,4,2],[3,3,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_48 : (Z [2,1,3,1,1] : ℂ) + (Z [2,2,2,1,1] : ℂ) + (Z [2,3,1,1,1] : ℂ) + (-1) * (Z [2,3,1,2] : ℂ) + (-1) * (Z [2,3,2,1] : ℂ) + (-1) * (Z [2,4,1,1] : ℂ) + (-1) * (Z [3,3,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [3,1,1])
    (s := [[2,1,3,1,1],[2,1,3,1,1],[2,2,2,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,1,1]])
    (t := [[2,1,3,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,1,1],[2,3,1,2],[2,3,2,1],[2,4,1,1],[3,3,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_49 : (Z [2,1,2,3] : ℂ) + (Z [2,2,1,3] : ℂ) + (Z [2,2,2,2] : ℂ) + (Z [2,2,3,1] : ℂ) + (-1) * (Z [2,2,4] : ℂ) + (-1) * (Z [2,3,3] : ℂ) + (-1) * (Z [3,2,3] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [2,3])
    (s := [[2,1,2,3],[2,1,2,3],[2,2,1,3],[2,2,1,3],[2,2,2,2],[2,2,3,1],[2,2,3,1]])
    (t := [[2,1,2,3],[2,2,1,3],[2,2,3,1],[2,2,4],[2,3,3],[3,2,3]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_50 : (Z [2,1,2,2,1] : ℂ) + (Z [2,2,1,2,1] : ℂ) + (Z [2,2,2,1,1] : ℂ) + (-1) * (Z [2,2,2,2] : ℂ) + (-1) * (Z [2,2,3,1] : ℂ) + (-1) * (Z [2,3,2,1] : ℂ) + (-1) * (Z [3,2,2,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [2,2,1])
    (s := [[2,1,2,2,1],[2,1,2,2,1],[2,2,1,2,1],[2,2,1,2,1],[2,2,2,1,1],[2,2,2,1,1],[2,2,2,1,1]])
    (t := [[2,1,2,2,1],[2,2,1,2,1],[2,2,2,1,1],[2,2,2,1,1],[2,2,2,2],[2,2,3,1],[2,3,2,1],[3,2,2,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_51 : (Z [2,1,2,1,2] : ℂ) + (Z [2,2,1,1,2] : ℂ) + (Z [2,2,1,2,1] : ℂ) + (-1) * (Z [2,2,1,3] : ℂ) + (-1) * (Z [2,2,2,2] : ℂ) + (-1) * (Z [2,3,1,2] : ℂ) + (-1) * (Z [3,2,1,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [2,1,2])
    (s := [[2,1,2,1,2],[2,1,2,1,2],[2,2,1,1,2],[2,2,1,1,2],[2,2,1,1,2],[2,2,1,2,1],[2,2,1,2,1]])
    (t := [[2,1,2,1,2],[2,2,1,1,2],[2,2,1,1,2],[2,2,1,2,1],[2,2,1,3],[2,2,2,2],[2,3,1,2],[3,2,1,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_52 : (Z [2,1,2,1,1,1] : ℂ) + (Z [2,2,1,1,1,1] : ℂ) + (-1) * (Z [2,2,1,1,2] : ℂ) + (-1) * (Z [2,2,1,2,1] : ℂ) + (-1) * (Z [2,2,2,1,1] : ℂ) + (-1) * (Z [2,3,1,1,1] : ℂ) + (-1) * (Z [3,2,1,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [2,1,1,1])
    (s := [[2,1,2,1,1,1],[2,1,2,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1]])
    (t := [[2,1,2,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,1,1],[2,2,1,1,2],[2,2,1,2,1],[2,2,2,1,1],[2,3,1,1,1],[3,2,1,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_53 : (Z [2,1,1,4] : ℂ) + (Z [2,1,2,3] : ℂ) + (Z [2,1,3,2] : ℂ) + (Z [2,1,4,1] : ℂ) + (-1) * (Z [2,1,5] : ℂ) + (-1) * (Z [2,2,4] : ℂ) + (-1) * (Z [3,1,4] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,4])
    (s := [[2,1,1,4],[2,1,1,4],[2,1,1,4],[2,1,2,3],[2,1,3,2],[2,1,4,1],[2,1,4,1]])
    (t := [[2,1,1,4],[2,1,1,4],[2,1,4,1],[2,1,5],[2,2,4],[3,1,4]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_54 : (Z [2,1,1,3,1] : ℂ) + (Z [2,1,2,2,1] : ℂ) + (Z [2,1,3,1,1] : ℂ) + (-1) * (Z [2,1,3,2] : ℂ) + (-1) * (Z [2,1,4,1] : ℂ) + (-1) * (Z [2,2,3,1] : ℂ) + (-1) * (Z [3,1,3,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,3,1])
    (s := [[2,1,1,3,1],[2,1,1,3,1],[2,1,1,3,1],[2,1,2,2,1],[2,1,3,1,1],[2,1,3,1,1],[2,1,3,1,1]])
    (t := [[2,1,1,3,1],[2,1,1,3,1],[2,1,3,1,1],[2,1,3,1,1],[2,1,3,2],[2,1,4,1],[2,2,3,1],[3,1,3,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_55 : (Z [2,1,1,2,2] : ℂ) + (Z [2,1,2,1,2] : ℂ) + (Z [2,1,2,2,1] : ℂ) + (-1) * (Z [2,1,2,3] : ℂ) + (-1) * (Z [2,1,3,2] : ℂ) + (-1) * (Z [2,2,2,2] : ℂ) + (-1) * (Z [3,1,2,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,2,2])
    (s := [[2,1,1,2,2],[2,1,1,2,2],[2,1,1,2,2],[2,1,2,1,2],[2,1,2,1,2],[2,1,2,2,1],[2,1,2,2,1]])
    (t := [[2,1,1,2,2],[2,1,1,2,2],[2,1,2,1,2],[2,1,2,2,1],[2,1,2,3],[2,1,3,2],[2,2,2,2],[3,1,2,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_56 : (Z [2,1,1,2,1,1] : ℂ) + (Z [2,1,2,1,1,1] : ℂ) + (-1) * (Z [2,1,2,1,2] : ℂ) + (-1) * (Z [2,1,2,2,1] : ℂ) + (-1) * (Z [2,1,3,1,1] : ℂ) + (-1) * (Z [2,2,2,1,1] : ℂ) + (-1) * (Z [3,1,2,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,2,1,1])
    (s := [[2,1,1,2,1,1],[2,1,1,2,1,1],[2,1,1,2,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1]])
    (t := [[2,1,1,2,1,1],[2,1,1,2,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,1,1],[2,1,2,1,2],[2,1,2,2,1],[2,1,3,1,1],[2,2,2,1,1],[3,1,2,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_57 : (Z [2,1,1,1,3] : ℂ) + (Z [2,1,1,2,2] : ℂ) + (Z [2,1,1,3,1] : ℂ) + (-1) * (Z [2,1,1,4] : ℂ) + (-1) * (Z [2,1,2,3] : ℂ) + (-1) * (Z [2,2,1,3] : ℂ) + (-1) * (Z [3,1,1,3] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,1,3])
    (s := [[2,1,1,1,3],[2,1,1,1,3],[2,1,1,1,3],[2,1,1,1,3],[2,1,1,2,2],[2,1,1,3,1],[2,1,1,3,1]])
    (t := [[2,1,1,1,3],[2,1,1,1,3],[2,1,1,1,3],[2,1,1,3,1],[2,1,1,4],[2,1,2,3],[2,2,1,3],[3,1,1,3]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_58 : (Z [2,1,1,1,2,1] : ℂ) + (Z [2,1,1,2,1,1] : ℂ) + (-1) * (Z [2,1,1,2,2] : ℂ) + (-1) * (Z [2,1,1,3,1] : ℂ) + (-1) * (Z [2,1,2,2,1] : ℂ) + (-1) * (Z [2,2,1,2,1] : ℂ) + (-1) * (Z [3,1,1,2,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,1,2,1])
    (s := [[2,1,1,1,2,1],[2,1,1,1,2,1],[2,1,1,1,2,1],[2,1,1,1,2,1],[2,1,1,2,1,1],[2,1,1,2,1,1],[2,1,1,2,1,1]])
    (t := [[2,1,1,1,2,1],[2,1,1,1,2,1],[2,1,1,1,2,1],[2,1,1,2,1,1],[2,1,1,2,1,1],[2,1,1,2,2],[2,1,1,3,1],[2,1,2,2,1],[2,2,1,2,1],[3,1,1,2,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_59 : (Z [2,1,1,1,1,2] : ℂ) + (Z [2,1,1,1,2,1] : ℂ) + (-1) * (Z [2,1,1,1,3] : ℂ) + (-1) * (Z [2,1,1,2,2] : ℂ) + (-1) * (Z [2,1,2,1,2] : ℂ) + (-1) * (Z [2,2,1,1,2] : ℂ) + (-1) * (Z [3,1,1,1,2] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,1,1,2])
    (s := [[2,1,1,1,1,2],[2,1,1,1,1,2],[2,1,1,1,1,2],[2,1,1,1,1,2],[2,1,1,1,1,2],[2,1,1,1,2,1],[2,1,1,1,2,1]])
    (t := [[2,1,1,1,1,2],[2,1,1,1,1,2],[2,1,1,1,1,2],[2,1,1,1,1,2],[2,1,1,1,2,1],[2,1,1,1,3],[2,1,1,2,2],[2,1,2,1,2],[2,2,1,1,2],[3,1,1,1,2]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_60 : (Z [2,1,1,1,1,1,1] : ℂ) + (-1) * (Z [2,1,1,1,1,2] : ℂ) + (-1) * (Z [2,1,1,1,2,1] : ℂ) + (-1) * (Z [2,1,1,2,1,1] : ℂ) + (-1) * (Z [2,1,2,1,1,1] : ℂ) + (-1) * (Z [2,2,1,1,1,1] : ℂ) + (-1) * (Z [3,1,1,1,1,1] : ℂ) = 0 := by
  have e := reg_numeric (a := 2) (w := [1,1,1,1,1])
    (s := [[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1]])
    (t := [[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,1,1,1,1,2],[2,1,1,1,2,1],[2,1,1,2,1,1],[2,1,2,1,1,1],[2,2,1,1,1,1],[3,1,1,1,1,1]])
    (by decide) rfl rfl (by decide) (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add] at ce
  linear_combination ce

private theorem raw8_61 : (Z [2,4,1,1] : ℂ) + (Z [4,2,1,1] : ℂ) + (Z [4,1,2,1] : ℂ) + (Z [4,1,1,2] : ℂ) + (Z [4,1,3] : ℂ) + (Z [4,3,1] : ℂ) + (Z [6,1,1] : ℂ) = (Z [2] : ℂ) * (Z [4,1,1] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [4,1,1])
    (l := [[2,4,1,1],[4,2,1,1],[4,1,2,1],[4,1,1,2],[4,1,3],[4,3,1],[6,1,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem raw8_62 : (3) * (Z [2,2,2,1,1] : ℂ) + (Z [2,2,1,2,1] : ℂ) + (Z [2,2,1,1,2] : ℂ) + (Z [2,2,1,3] : ℂ) + (Z [2,2,3,1] : ℂ) + (Z [2,4,1,1] : ℂ) + (Z [4,2,1,1] : ℂ) = (Z [2] : ℂ) * (Z [2,2,1,1] : ℂ) := by
  have e := stuff_numeric (u := [2]) (v := [2,2,1,1])
    (l := [[2,2,2,1,1],[2,2,2,1,1],[2,2,2,1,1],[2,2,1,2,1],[2,2,1,1,2],[2,2,1,3],[2,2,3,1],[2,4,1,1],[4,2,1,1]])
    (by decide) (by decide) rfl (by decide)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  have ce := congrArg Complex.ofReal e
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at ce
  linear_combination ce

private theorem pivot_z2111111 : (Z [2,1,1,1,1,1,1] : ℂ) + (-1) * (Z [2,1,1,1,1,2] : ℂ) + (-1) * (Z [2,1,1,1,2,1] : ℂ) + (-1) * (Z [2,1,1,2,1,1] : ℂ) + (-1) * (Z [2,1,2,1,1,1] : ℂ) + (-1) * (Z [2,2,1,1,1,1] : ℂ) + (-1) * (Z [3,1,1,1,1,1] : ℂ) = 0 := by
  have e := raw8_60
  linear_combination e

private theorem pivot_z8 : (2) * (Z [4,4] : ℂ) + (Z [8] : ℂ) = (4/25) * (Z [2] : ℂ)^4 := by
  have e := raw8_0
  rw [value_z4] at e
  linear_combination e

private theorem pivot_z211112 : (Z [2,1,1,1,1,2] : ℂ) + (2) * (Z [2,1,1,1,2,1] : ℂ) + (3) * (Z [2,1,1,2,1,1] : ℂ) + (4) * (Z [2,1,2,1,1,1] : ℂ) + (6) * (Z [2,2,1,1,1,1] : ℂ) + (12) * (Z [3,1,1,1,1,1] : ℂ) = (8/35) * (Z [2] : ℂ)^4 := by
  have e := raw8_29
  rw [value_z21111] at e
  linear_combination e

private theorem pivot_z21113 : (Z [2,1,1,1,3] : ℂ) + (Z [2,1,1,2,2] : ℂ) + (Z [2,1,1,3,1] : ℂ) + (-1) * (Z [2,1,1,4] : ℂ) + (-1) * (Z [2,1,2,3] : ℂ) + (-1) * (Z [2,2,1,3] : ℂ) + (-1) * (Z [3,1,1,3] : ℂ) = 0 := by
  have e := raw8_57
  linear_combination e

private theorem pivot_z21122 : (Z [2,1,1,2,2] : ℂ) + (Z [2,1,2,1,2] : ℂ) + (Z [2,1,2,2,1] : ℂ) + (-1) * (Z [2,1,2,3] : ℂ) + (-1) * (Z [2,1,3,2] : ℂ) + (-1) * (Z [2,2,2,2] : ℂ) + (-1) * (Z [3,1,2,2] : ℂ) = 0 := by
  have e := raw8_55
  linear_combination e

private theorem pivot_z2114 : (Z [2,1,1,4] : ℂ) + (Z [2,1,2,3] : ℂ) + (Z [2,1,3,2] : ℂ) + (Z [2,1,4,1] : ℂ) + (-1) * (Z [2,1,5] : ℂ) + (-1) * (Z [2,2,4] : ℂ) + (-1) * (Z [3,1,4] : ℂ) = 0 := by
  have e := raw8_53
  linear_combination e

private theorem pivot_z26 : (Z [2,6] : ℂ) + (-2) * (Z [4,4] : ℂ) + (Z [6,2] : ℂ) = (12/175) * (Z [2] : ℂ)^4 := by
  have e := raw8_1
  rw [value_z6] at e
  linear_combination e + (-1) * pivot_z8

private theorem pivot_z211121 : (Z [2,1,1,1,2,1] : ℂ) + (3) * (Z [2,1,1,2,1,1] : ℂ) + (7) * (Z [2,1,2,1,1,1] : ℂ) + (15) * (Z [2,2,1,1,1,1] : ℂ) + (30) * (Z [3,1,1,1,1,1] : ℂ) = (4/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_15
  rw [value_z21, value_z2111] at e
  linear_combination e

private theorem pivot_z211211 : (2) * (Z [2,1,1,2,1,1] : ℂ) + (8) * (Z [2,1,2,1,1,1] : ℂ) + (20) * (Z [2,2,1,1,1,1] : ℂ) + (40) * (Z [3,1,1,1,1,1] : ℂ) = (4/25) * (Z [2] : ℂ)^4 := by
  have e := raw8_9
  rw [value_z211] at e
  linear_combination e

private theorem pivot_z2123 : (Z [2,1,2,3] : ℂ) + (Z [2,1,3,2] : ℂ) + (Z [2,1,5] : ℂ) + (2) * (Z [2,2,1,3] : ℂ) + (Z [4,1,3] : ℂ) = (-13/70) * (Z [2] : ℂ)^4 + (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-1) * (Z [2,3,3] : ℂ) := by
  have e := raw8_19
  rw [value_z213] at e
  linear_combination e

private theorem pivot_z35 : (Z [3,5] : ℂ) + (-2) * (Z [4,4] : ℂ) + (Z [5,3] : ℂ) = (-4/25) * (Z [2] : ℂ)^4 + (4/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_2
  rw [value_z5] at e
  linear_combination e + (-1) * pivot_z8

private theorem pivot_z41111 : (Z [2,3,1,1,1] : ℂ) + (Z [3,1,1,1,2] : ℂ) + (2) * (Z [3,1,1,2,1] : ℂ) + (3) * (Z [3,1,2,1,1] : ℂ) + (6) * (Z [3,2,1,1,1] : ℂ) + (15) * (Z [4,1,1,1,1] : ℂ) = (6/35) * (Z [2] : ℂ)^4 + (-1/2) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 := by
  have e := raw8_27
  rw [value_z3111] at e
  linear_combination e

private theorem pivot_z224 : (4) * (Z [2,2,2,2] : ℂ) + (Z [2,2,4] : ℂ) + (Z [2,4,2] : ℂ) + (Z [4,2,2] : ℂ) = (3/70) * (Z [2] : ℂ)^4 := by
  have e := raw8_7
  rw [value_z222] at e
  linear_combination e

private theorem pivot_z21131 : (Z [2,1,1,3,1] : ℂ) + (Z [2,1,2,2,1] : ℂ) + (Z [2,1,3,1,1] : ℂ) + (-1) * (Z [2,1,3,2] : ℂ) + (-1) * (Z [2,1,4,1] : ℂ) + (-1) * (Z [2,2,3,1] : ℂ) + (-1) * (Z [3,1,3,1] : ℂ) = 0 := by
  have e := raw8_54
  linear_combination e

private theorem pivot_z2141 : (Z [2,1,4,1] : ℂ) + (Z [2,2,3,1] : ℂ) + (Z [2,3,2,1] : ℂ) + (Z [2,4,1,1] : ℂ) + (-1) * (Z [2,4,2] : ℂ) + (-1) * (Z [2,5,1] : ℂ) + (-1) * (Z [3,4,1] : ℂ) = 0 := by
  have e := raw8_46
  linear_combination e

private theorem pivot_z2132 : (Z [2,1,3,2] : ℂ) + (Z [2,2,2,2] : ℂ) + (Z [2,3,1,2] : ℂ) + (Z [2,3,2,1] : ℂ) + (-1) * (Z [2,4,2] : ℂ) + (-1) * (Z [3,3,2] : ℂ) = (Z [2,3,3] : ℂ) := by
  have e := raw8_47
  linear_combination e

private theorem pivot_z215 : (Z [2,1,5] : ℂ) + (Z [2,5,1] : ℂ) + (2) * (Z [4,4] : ℂ) + (Z [5,2,1] : ℂ) + (-1) * (Z [6,2] : ℂ) + (Z [7,1] : ℂ) = (-12/175) * (Z [2] : ℂ)^4 + (4/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_12
  rw [value_z21, value_z5] at e
  linear_combination e + (-1) * pivot_z26

private theorem pivot_z3113 : (Z [3,1,1,3] : ℂ) + (Z [3,1,3,1] : ℂ) + (Z [3,1,4] : ℂ) + (2) * (Z [3,3,1,1] : ℂ) + (Z [3,4,1] : ℂ) + (Z [6,1,1] : ℂ) = (-1/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (4/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_20
  rw [value_z311] at e
  linear_combination e

private theorem pivot_z5111 : (Z [2,4,1,1] : ℂ) + (2) * (Z [3,3,1,1] : ℂ) + (Z [4,1,1,2] : ℂ) + (2) * (Z [4,1,2,1] : ℂ) + (6) * (Z [4,2,1,1] : ℂ) + (16) * (Z [5,1,1,1] : ℂ) = (23/70) * (Z [2] : ℂ)^4 + (-1) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 := by
  have e := raw8_25
  rw [value_z411] at e
  linear_combination e

private theorem pivot_z242 : (Z [2,4,2] : ℂ) + (2) * (Z [4,2,2] : ℂ) + (Z [4,4] : ℂ) + (Z [6,2] : ℂ) = (-32/105) * (Z [2] : ℂ)^4 + (Z [2] : ℂ) * (Z [3] : ℂ)^2 := by
  have e := raw8_3
  rw [value_z42] at e
  linear_combination e

private theorem pivot_z2222 : (-8) * (Z [2,2,2,2] : ℂ) + (4) * (Z [4,4] : ℂ) = (3/175) * (Z [2] : ℂ)^4 := by
  have e := raw8_4
  rw [value_z24] at e
  linear_combination e + (-1) * pivot_z26 + (-2) * pivot_z224 + pivot_z242

private theorem pivot_z31112 : (Z [2,2,1,1,1,1] : ℂ) + (1/15) * (Z [2,3,1,1,1] : ℂ) + (Z [3,1,1,1,1,1] : ℂ) + (-14/15) * (Z [3,1,1,1,2] : ℂ) + (-13/15) * (Z [3,1,1,2,1] : ℂ) + (-4/5) * (Z [3,1,2,1,1] : ℂ) + (-3/5) * (Z [3,2,1,1,1] : ℂ) = (2/175) * (Z [2] : ℂ)^4 + (-1/30) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 := by
  have e := raw8_45
  linear_combination e + (1/15) * pivot_z41111

private theorem pivot_z212111 : (Z [2,1,2,1,1,1] : ℂ) + (Z [2,2,1,1,1,1] : ℂ) + (-1) * (Z [2,2,1,1,2] : ℂ) + (-1) * (Z [2,2,1,2,1] : ℂ) + (-1) * (Z [2,2,2,1,1] : ℂ) + (-1) * (Z [2,3,1,1,1] : ℂ) + (-1) * (Z [3,2,1,1,1] : ℂ) = 0 := by
  have e := raw8_52
  linear_combination e

private theorem pivot_z21212 : (Z [2,1,2,1,2] : ℂ) + (Z [2,2,1,1,2] : ℂ) + (Z [2,2,1,2,1] : ℂ) + (-1) * (Z [2,2,1,3] : ℂ) + (-1) * (Z [2,3,1,2] : ℂ) + (-1) * (Z [3,2,1,2] : ℂ) + (-1/2) * (Z [4,4] : ℂ) = (-3/1400) * (Z [2] : ℂ)^4 := by
  have e := raw8_51
  linear_combination e + (-1/8) * pivot_z2222

private theorem pivot_z21221 : (Z [2,1,2,2,1] : ℂ) + (Z [2,2,1,2,1] : ℂ) + (Z [2,2,2,1,1] : ℂ) + (-1) * (Z [2,2,3,1] : ℂ) + (-1) * (Z [2,3,2,1] : ℂ) + (-1) * (Z [3,2,2,1] : ℂ) + (-1/2) * (Z [4,4] : ℂ) = (-3/1400) * (Z [2] : ℂ)^4 := by
  have e := raw8_50
  linear_combination e + (-1/8) * pivot_z2222

private theorem pivot_z21311 : (Z [2,1,3,1,1] : ℂ) + (Z [2,2,2,1,1] : ℂ) + (Z [2,3,1,1,1] : ℂ) + (-1) * (Z [2,3,1,2] : ℂ) + (-1) * (Z [2,3,2,1] : ℂ) + (-1) * (Z [2,4,1,1] : ℂ) + (-1) * (Z [3,3,1,1] : ℂ) = 0 := by
  have e := raw8_48
  linear_combination e

private theorem pivot_z22112 : (Z [2,2,1,1,2] : ℂ) + (2) * (Z [2,2,1,2,1] : ℂ) + (5) * (Z [2,2,2,1,1] : ℂ) + (8) * (Z [2,3,1,1,1] : ℂ) + (4) * (Z [3,1,2,1,1] : ℂ) + (8) * (Z [3,2,1,1,1] : ℂ) = (-32/105) * (Z [2] : ℂ)^4 + (Z [2] : ℂ) * (Z [3] : ℂ)^2 := by
  have e := raw8_28
  rw [value_z2211] at e
  linear_combination e

private theorem pivot_z314 : (Z [3,1,4] : ℂ) + (Z [3,4,1] : ℂ) + (Z [4,3,1] : ℂ) + (2) * (Z [4,4] : ℂ) + (-1) * (Z [5,3] : ℂ) + (Z [7,1] : ℂ) = (1/5) * (Z [2] : ℂ)^4 + (-4/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_13
  rw [value_z31, value_z4] at e
  linear_combination e + (-1) * pivot_z35

private theorem pivot_z323 : (Z [3,2,3] : ℂ) + (2) * (Z [4,4] : ℂ) + (Z [5,3] : ℂ) + (-1) * (Z [6,2] : ℂ) = (-12/175) * (Z [2] : ℂ)^4 + (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-2) * (Z [2,3,3] : ℂ) := by
  have e := raw8_6
  linear_combination e + (-1) * pivot_z26

private theorem pivot_z332 : (2) * (Z [3,3,2] : ℂ) + (-2) * (Z [5,3] : ℂ) + (2) * (Z [6,2] : ℂ) = (8/35) * (Z [2] : ℂ)^4 + (1/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-22/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (2) * (Z [2,3,3] : ℂ) := by
  have e := raw8_5
  rw [value_z32] at e
  linear_combination e + (-1) * pivot_z35 + (-1) * pivot_z323

private theorem pivot_z3122 : (Z [3,1,2,2] : ℂ) + (Z [3,2,1,2] : ℂ) + (Z [3,2,2,1] : ℂ) + (-1) * (Z [4,2,2] : ℂ) + (5/2) * (Z [4,4] : ℂ) = (67/1400) * (Z [2] : ℂ)^4 + (1/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-1) * (Z [2,3,3] : ℂ) := by
  have e := raw8_40
  linear_combination e + (1/8) * pivot_z2222 + pivot_z323 + (1/2) * pivot_z332

private theorem pivot_z2312 : (2) * (Z [2,2,3,1] : ℂ) + (Z [2,3,1,2] : ℂ) + (Z [2,3,2,1] : ℂ) + (Z [2,5,1] : ℂ) + (Z [4,3,1] : ℂ) = (53/105) * (Z [2] : ℂ)^4 + (-3/2) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-1) * (Z [2,3,3] : ℂ) := by
  have e := raw8_18
  rw [value_z231] at e
  linear_combination e

private theorem pivot_z413 : (Z [3,4,1] : ℂ) + (Z [4,1,3] : ℂ) + (Z [4,3,1] : ℂ) + (Z [4,4] : ℂ) + (Z [7,1] : ℂ) = (-1/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (4/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_11
  rw [value_z41] at e
  linear_combination e

private theorem pivot_z512 : (Z [2,5,1] : ℂ) + (Z [5,1,2] : ℂ) + (Z [5,2,1] : ℂ) + (Z [5,3] : ℂ) + (Z [7,1] : ℂ) = (6/35) * (Z [2] : ℂ)^4 + (-1/2) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 := by
  have e := raw8_10
  rw [value_z51] at e
  linear_combination e

private theorem pivot_z31121 : (Z [2,2,1,2,1] : ℂ) + (Z [3,1,1,2,1] : ℂ) + (Z [3,1,2,1,1] : ℂ) + (-1) * (Z [3,1,3,1] : ℂ) + (Z [3,2,1,2] : ℂ) + (-1) * (Z [4,1,2,1] : ℂ) + (-1) * (Z [4,2,2] : ℂ) + (5/2) * (Z [4,4] : ℂ) = (67/1400) * (Z [2] : ℂ)^4 + (1/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-1) * (Z [2,3,3] : ℂ) := by
  have e := raw8_43
  linear_combination e + pivot_z3122

private theorem pivot_z2321 : (Z [2,3,2,1] : ℂ) + (Z [3,2,1,2] : ℂ) + (5) * (Z [3,2,2,1] : ℂ) + (6) * (Z [3,3,1,1] : ℂ) + (6) * (Z [4,1,2,1] : ℂ) + (9) * (Z [4,2,1,1] : ℂ) = (-29/30) * (Z [2] : ℂ)^4 + (3) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 := by
  have e := raw8_26
  rw [value_z321] at e
  linear_combination e

private theorem pivot_z3131 : (2) * (Z [3,1,3,1] : ℂ) + (4) * (Z [3,3,1,1] : ℂ) + (2) * (Z [3,4,1] : ℂ) + (2) * (Z [5,3] : ℂ) + (2) * (Z [6,1,1] : ℂ) + (-1) * (Z [6,2] : ℂ) = (-153/700) * (Z [2] : ℂ)^4 + (-1/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (22/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-2) * (Z [2,3,3] : ℂ) := by
  have e := raw8_21
  rw [value_z31] at e
  linear_combination e + (-1) * pivot_z332

private theorem pivot_z22211 : (Z [2,2,2,1,1] : ℂ) + (Z [3,1,2,1,1] : ℂ) + (Z [3,2,1,1,1] : ℂ) + (-1) * (Z [3,2,1,2] : ℂ) + (-1) * (Z [3,2,2,1] : ℂ) + (-1) * (Z [3,3,1,1] : ℂ) + (-1) * (Z [4,2,1,1] : ℂ) = 0 := by
  have e := raw8_41
  linear_combination e

private theorem pivot_z251 : (-1) * (Z [2,5,1] : ℂ) + (-1) * (Z [4,2,2] : ℂ) + (-1) * (Z [4,4] : ℂ) + (-1) * (Z [5,3] : ℂ) + (-3) * (Z [6,2] : ℂ) + (-1) * (Z [7,1] : ℂ) = (2/105) * (Z [2] : ℂ)^4 + (-5/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (11/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-1) * (Z [2,3,3] : ℂ) := by
  have e := raw8_32
  linear_combination e + (-1) * pivot_z242 + (-1/2) * pivot_z332 + (-1) * pivot_z512

private theorem pivot_z2213 : (-1) * (Z [2,2,1,3] : ℂ) + (-1) * (Z [2,2,3,1] : ℂ) + (Z [3,4,1] : ℂ) + (Z [4,2,2] : ℂ) + (8) * (Z [4,4] : ℂ) + (Z [5,2,1] : ℂ) + (-1) * (Z [6,2] : ℂ) + (2) * (Z [7,1] : ℂ) = (-601/2100) * (Z [2] : ℂ)^4 + (8/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (4/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (3) * (Z [2,3,3] : ℂ) := by
  have e := raw8_49
  linear_combination e + (-1) * pivot_z2123 + pivot_z224 + pivot_z2132 + pivot_z215 + (3/4) * pivot_z2222 + pivot_z323 + (1/2) * pivot_z332 + (-1) * pivot_z2312 + pivot_z413

private theorem pivot_z4112 : (Z [2,4,1,1] : ℂ) + (-1) * (Z [3,4,1] : ℂ) + (Z [4,1,1,2] : ℂ) + (Z [4,1,2,1] : ℂ) + (Z [4,2,1,1] : ℂ) + (-1) * (Z [4,4] : ℂ) + (Z [6,1,1] : ℂ) + (-1) * (Z [7,1] : ℂ) = (23/70) * (Z [2] : ℂ)^4 + (-8/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-4/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_61
  rw [value_z411] at e
  linear_combination e + (-1) * pivot_z413

private theorem pivot_z2231 : (Z [2,2,3,1] : ℂ) + (Z [3,2,2,1] : ℂ) + (-1) * (Z [3,3,1,1] : ℂ) + (-2) * (Z [3,4,1] : ℂ) + (-1) * (Z [4,3,1] : ℂ) + (-2) * (Z [5,3] : ℂ) + (-1) * (Z [6,1,1] : ℂ) + (3/2) * (Z [6,2] : ℂ) = (313/1400) * (Z [2] : ℂ)^4 + (1/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-22/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (2) * (Z [2,3,3] : ℂ) := by
  have e := raw8_39
  linear_combination e + (1/2) * pivot_z332 + (-1/2) * pivot_z3131

private theorem pivot_z431 : (11) * (Z [4,2,2] : ℂ) + (4) * (Z [4,3,1] : ℂ) + (7) * (Z [4,4] : ℂ) + (2) * (Z [5,3] : ℂ) + (21) * (Z [6,2] : ℂ) = (-184/105) * (Z [2] : ℂ)^4 + (25/3) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-22/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (6) * (Z [2,3,3] : ℂ) := by
  have e := raw8_24
  rw [value_z42] at e
  linear_combination e + (-1) * pivot_z242 + (-1) * pivot_z332 + (-8) * pivot_z512 + (-8) * pivot_z251

private theorem pivot_z71 : (9) * (Z [4,4] : ℂ) + (2) * (Z [5,3] : ℂ) + (5) * (Z [6,2] : ℂ) + (12) * (Z [7,1] : ℂ) = (12/25) * (Z [2] : ℂ)^4 + (-8/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-4/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_22
  rw [value_z6] at e
  linear_combination e + (-1) * pivot_z26 + (-2) * pivot_z35

private theorem pivot_z53 : (-35/2) * (Z [4,4] : ℂ) + (Z [5,3] : ℂ) + (5/2) * (Z [6,2] : ℂ) = (-26/25) * (Z [2] : ℂ)^4 + (20/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (10/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_14
  rw [value_z5] at e
  linear_combination e + (-1) * pivot_z35 + (-5/2) * pivot_z71

private theorem pivot_z44 : (-14/3) * (Z [4,4] : ℂ) = (-4/75) * (Z [2] : ℂ)^4 := by
  have e := raw8_8
  rw [value_z4] at e
  linear_combination e + (-10/3) * pivot_z71 + (-4/3) * pivot_z53

private theorem pivot_z422 : (15/4) * (Z [4,2,2] : ℂ) = (8/7) * (Z [2] : ℂ)^4 + (-25/12) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-25/6) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (5/2) * (Z [2,3,3] : ℂ) := by
  have e := raw8_38
  linear_combination e + pivot_z35 + (-1) * pivot_z224 + pivot_z242 + (-1/2) * pivot_z2222 + (-1) * pivot_z314 + (-1) * pivot_z323 + (-1/2) * pivot_z332 + (1/4) * pivot_z431 + (1/12) * pivot_z71 + (-8/3) * pivot_z53 + (247/28) * pivot_z44

private theorem pivot_z341 : (-1) * (Z [3,4,1] : ℂ) + (6) * (Z [6,2] : ℂ) = (-892/525) * (Z [2] : ℂ)^4 + (14/3) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (5/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (1/3) * (Z [2,3,3] : ℂ) := by
  have e := raw8_34
  linear_combination e + (-1) * pivot_z323 + (-1) * pivot_z413 + (1/12) * pivot_z71 + (11/6) * pivot_z53 + (-53/7) * pivot_z44 + (-4/15) * pivot_z422

private theorem pivot_z521 : (Z [5,2,1] : ℂ) + (Z [6,1,1] : ℂ) + (1/2) * (Z [6,2] : ℂ) = (-517/525) * (Z [2] : ℂ)^4 + (43/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (16/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (1/3) * (Z [2,3,3] : ℂ) := by
  have e := raw8_31
  linear_combination e + pivot_z251 + (-1/4) * pivot_z431 + (1/6) * pivot_z71 + (7/6) * pivot_z53 + (-65/14) * pivot_z44 + pivot_z422 + pivot_z341

private theorem pivot_z611 : (10) * (Z [6,1,1] : ℂ) = (122/35) * (Z [2] : ℂ)^4 + (-25/3) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-20/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_23
  rw [value_z51] at e
  linear_combination e + (-1) * pivot_z512 + (-3/4) * pivot_z431 + (1/12) * pivot_z71 + (7/3) * pivot_z53 + (-68/7) * pivot_z44 + (11/5) * pivot_z422 + (2) * pivot_z341 + (-5) * pivot_z521

private theorem pivot_z3212 : (-1) * (Z [3,2,1,2] : ℂ) + (-3) * (Z [3,3,1,1] : ℂ) + (9/2) * (Z [6,2] : ℂ) = (-958/525) * (Z [2] : ℂ)^4 + (29/6) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (2) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (10/3) * (Z [2,3,3] : ℂ) := by
  have e := raw8_42
  linear_combination e + (-1) * pivot_z3113 + (2) * pivot_z314 + pivot_z323 + (-1) * pivot_z3122 + pivot_z413 + pivot_z2213 + pivot_z2231 + (-1/2) * pivot_z431 + (-5/12) * pivot_z71 + (29/6) * pivot_z53 + (-17) * pivot_z44 + (14/15) * pivot_z422 + pivot_z341 + (-1) * pivot_z521 + (3/10) * pivot_z611

private theorem pivot_z3221 : (-4) * (Z [3,2,2,1] : ℂ) + (-3) * (Z [3,3,1,1] : ℂ) + (-5) * (Z [4,1,2,1] : ℂ) + (-8) * (Z [4,2,1,1] : ℂ) = (133/150) * (Z [2] : ℂ)^4 + (-8/3) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-8/3) * (Z [2,3,3] : ℂ) := by
  have e := raw8_35
  linear_combination e + (-1) * pivot_z2321 + (1/4) * pivot_z431 + (-1/2) * pivot_z53 + (9/4) * pivot_z44 + (-7/15) * pivot_z422 + pivot_z521 + (-1/10) * pivot_z611 + (-1) * pivot_z3212

private theorem pivot_z2411 : (Z [2,4,1,1] : ℂ) + (7/8) * (Z [3,3,1,1] : ℂ) + (-1/16) * (Z [4,1,2,1] : ℂ) + (11/16) * (Z [4,2,1,1] : ℂ) + (-27/8) * (Z [6,2] : ℂ) = (2663/2800) * (Z [2] : ℂ)^4 + (-779/288) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-95/144) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-17/48) * (Z [2,3,3] : ℂ) := by
  have e := raw8_33
  linear_combination e + (-1/16) * pivot_z5111 + pivot_z512 + pivot_z251 + (1/16) * pivot_z4112 + (1/192) * pivot_z71 + (-1/96) * pivot_z53 + (-5/28) * pivot_z44 + (4/15) * pivot_z422 + (-1/16) * pivot_z341 + (3/32) * pivot_z611

private theorem pivot_z3311 : (1/4) * (Z [3,3,1,1] : ℂ) + (-1/4) * (Z [4,1,2,1] : ℂ) + (-1) * (Z [4,2,1,1] : ℂ) + (-3) * (Z [6,2] : ℂ) = (1393/600) * (Z [2] : ℂ)^4 + (-50/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-40/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-2/3) * (Z [2,3,3] : ℂ) := by
  have e := raw8_17
  rw [value_z312] at e
  linear_combination e + (-1) * pivot_z314 + (-1/2) * pivot_z332 + (-2) * pivot_z3122 + (-1) * pivot_z2312 + (-1) * pivot_z512 + pivot_z2321 + (-2) * pivot_z251 + (2) * pivot_z2231 + pivot_z431 + (-1) * pivot_z53 + (117/28) * pivot_z44 + (-4) * pivot_z422 + (-5) * pivot_z341 + pivot_z521 + (1/10) * pivot_z611 + (5/4) * pivot_z3221

private theorem pivot_z4121 : (-11/4) * (Z [4,1,2,1] : ℂ) + (-53/4) * (Z [4,2,1,1] : ℂ) + (-135/2) * (Z [6,2] : ℂ) = (22934/525) * (Z [2] : ℂ)^4 + (-2545/24) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-319/4) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-137/12) * (Z [2,3,3] : ℂ) := by
  have e := raw8_30
  rw [value_z31] at e
  linear_combination e + (-9/4) * pivot_z5111 + (-1) * pivot_z3131 + (9/4) * pivot_z4112 + (3/16) * pivot_z71 + (13/8) * pivot_z53 + (-87/14) * pivot_z44 + (-17/4) * pivot_z341 + (-1/40) * pivot_z611 + (1/2) * pivot_z3221 + (16) * pivot_z3311

private theorem pivot_z4211 : (120/11) * (Z [4,2,1,1] : ℂ) + (1224/11) * (Z [6,2] : ℂ) = (-119859/1925) * (Z [2] : ℂ)^4 + (5072/33) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (320/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (208/11) * (Z [2,3,3] : ℂ) := by
  have e := raw8_16
  rw [value_z321] at e
  linear_combination e + (-1) * pivot_z323 + (-1) * pivot_z2321 + pivot_z53 + (-117/28) * pivot_z44 + pivot_z341 + (-1) * pivot_z521 + (1/10) * pivot_z611 + (-3/4) * pivot_z3221 + (15) * pivot_z3311 + (-24/11) * pivot_z4121

private theorem pivot_z62 : (117/5) * (Z [6,2] : ℂ) = (-28886/2625) * (Z [2] : ℂ)^4 + (416/15) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (52/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (52/15) * (Z [2,3,3] : ℂ) := by
  have e := raw8_36
  linear_combination e + (-1) * pivot_z2312 + pivot_z413 + pivot_z512 + pivot_z2321 + (-1) * pivot_z4112 + (2) * pivot_z2231 + (1/2) * pivot_z431 + (-1/4) * pivot_z71 + (5/2) * pivot_z53 + (-243/28) * pivot_z44 + (-6/5) * pivot_z422 + (-2) * pivot_z341 + (-1) * pivot_z521 + (2/5) * pivot_z611 + (2) * pivot_z3212 + (7/4) * pivot_z3221 + pivot_z2411 + (51/2) * pivot_z3311 + (-147/44) * pivot_z4121 + (-37/30) * pivot_z4211

private theorem pivot_z23111 : (-1) * (Z [2,2,1,2,1] : ℂ) + (-8) * (Z [2,3,1,1,1] : ℂ) + (-2) * (Z [3,1,2,1,1] : ℂ) + (-6) * (Z [3,2,1,1,1] : ℂ) = (158/75) * (Z [2] : ℂ)^4 + (-71/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-65/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (Z [2,3,3] : ℂ) := by
  have e := raw8_62
  rw [value_z2211] at e
  linear_combination e + (-1) * pivot_z22112 + (2) * pivot_z22211 + pivot_z2213 + (-1/6) * pivot_z71 + (1/3) * pivot_z53 + (1/7) * pivot_z44 + (-4/15) * pivot_z422 + pivot_z341 + (-1) * pivot_z521 + (1/10) * pivot_z611 + (-2) * pivot_z3212 + (-1/2) * pivot_z3221 + (-1) * pivot_z2411 + (-37/2) * pivot_z3311 + (115/44) * pivot_z4121 + (19/15) * pivot_z4211 + (-21/26) * pivot_z62

private theorem pivot_z22121 : (-1/14) * (Z [2,2,1,1,1,1] : ℂ) + (-5/112) * (Z [2,2,1,2,1] : ℂ) + (-1/14) * (Z [3,1,1,1,1,1] : ℂ) + (-17/56) * (Z [3,1,2,1,1] : ℂ) + (-3/56) * (Z [3,2,1,1,1] : ℂ) = (-1117/4200) * (Z [2] : ℂ)^4 + (383/672) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (75/112) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (79/336) * (Z [2,3,3] : ℂ) := by
  have e := raw8_37
  linear_combination e + (-1/15) * pivot_z41111 + (1/16) * pivot_z5111 + (-1/14) * pivot_z31112 + (1/14) * pivot_z31121 + (1/28) * pivot_z3131 + (15/16) * pivot_z4112 + (5/64) * pivot_z71 + (-51/224) * pivot_z53 + (165/196) * pivot_z44 + (2/105) * pivot_z422 + (-97/112) * pivot_z341 + (-113/1120) * pivot_z611 + (1/14) * pivot_z3212 + (-1) * pivot_z2411 + (23/7) * pivot_z3311 + (-43/154) * pivot_z4121 + (-1/280) * pivot_z4211 + (-107/364) * pivot_z62 + (13/112) * pivot_z23111

private theorem pivot_z31211 : (4) * (Z [2,2,1,1,1,1] : ℂ) + (16) * (Z [3,1,1,1,1,1] : ℂ) + (-1) * (Z [3,1,2,1,1] : ℂ) + (4) * (Z [3,2,1,1,1] : ℂ) = (-7144/1575) * (Z [2] : ℂ)^4 + (187/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (10) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (23/9) * (Z [2,3,3] : ℂ) := by
  have e := raw8_59
  linear_combination e + (-1) * pivot_z211112 + pivot_z21113 + pivot_z2114 + pivot_z211121 + pivot_z224 + (-1) * pivot_z21131 + (-2) * pivot_z2141 + (-2) * pivot_z2132 + pivot_z215 + pivot_z3113 + (-5) * pivot_z242 + (1/4) * pivot_z2222 + (-15/14) * pivot_z31112 + (-3) * pivot_z212111 + pivot_z21212 + pivot_z21221 + pivot_z21311 + (-3) * pivot_z22112 + (-1) * pivot_z332 + (4) * pivot_z2312 + (-13/14) * pivot_z31121 + (2) * pivot_z2321 + (-41/28) * pivot_z3131 + (10) * pivot_z22211 + (7) * pivot_z251 + (-2) * pivot_z2213 + (-8) * pivot_z2231 + (-3) * pivot_z431 + (5/6) * pivot_z71 + (-157/42) * pivot_z53 + (991/196) * pivot_z44 + (1402/105) * pivot_z422 + (197/14) * pivot_z341 + pivot_z521 + (-99/140) * pivot_z611 + (-139/14) * pivot_z3212 + (-9/4) * pivot_z3221 + (3) * pivot_z2411 + (-2481/14) * pivot_z3311 + (7649/308) * pivot_z4121 + (3177/280) * pivot_z4211 + (-1973/1092) * pivot_z62 + (-281/112) * pivot_z23111 + (13) * pivot_z22121

private theorem pivot_z32111 : (204/5) * (Z [2,2,1,1,1,1] : ℂ) + (762/5) * (Z [3,1,1,1,1,1] : ℂ) + (192/5) * (Z [3,2,1,1,1] : ℂ) = (-4404/125) * (Z [2] : ℂ)^4 + (408/5) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (76) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (16) * (Z [2,3,3] : ℂ) := by
  have e := raw8_58
  linear_combination e + pivot_z21122 + (-1) * pivot_z211121 + pivot_z211211 + pivot_z2123 + pivot_z21131 + pivot_z2141 + pivot_z2132 + (-1) * pivot_z215 + (2) * pivot_z242 + (-1) * pivot_z212111 + (-1) * pivot_z21212 + (-1) * pivot_z21221 + (-1) * pivot_z21311 + (1/2) * pivot_z332 + pivot_z3122 + (-3) * pivot_z2312 + (-1) * pivot_z413 + pivot_z31121 + (-1) * pivot_z2321 + pivot_z3131 + pivot_z22211 + (-5) * pivot_z251 + (3) * pivot_z2213 + (8) * pivot_z2231 + (3) * pivot_z431 + (-3/4) * pivot_z71 + (11/2) * pivot_z53 + (-72/7) * pivot_z44 + (-172/15) * pivot_z422 + (-13) * pivot_z341 + (-2) * pivot_z521 + (4/5) * pivot_z611 + pivot_z3212 + pivot_z3221 + (-2) * pivot_z2411 + (71) * pivot_z3311 + (-237/22) * pivot_z4121 + (-24/5) * pivot_z4211 + (-41/78) * pivot_z62 + (-112/5) * pivot_z22121 + (44/5) * pivot_z31211

private theorem pivot_z221111 : (27/16) * (Z [2,2,1,1,1,1] : ℂ) + (133/32) * (Z [3,1,1,1,1,1] : ℂ) = (-227/2800) * (Z [2] : ℂ)^4 + (11/72) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (47/144) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (1/4) * (Z [2,3,3] : ℂ) := by
  have e := raw8_56
  linear_combination e + (-1/2) * pivot_z211211 + (3) * pivot_z212111 + pivot_z21212 + pivot_z21221 + pivot_z21311 + (2) * pivot_z22112 + (2) * pivot_z2312 + (-8) * pivot_z22211 + (2) * pivot_z251 + (-1) * pivot_z2213 + (-4) * pivot_z2231 + (-3/2) * pivot_z431 + (1/3) * pivot_z71 + (-11/3) * pivot_z53 + (137/14) * pivot_z44 + (26/5) * pivot_z422 + (7) * pivot_z341 + pivot_z521 + (-1/2) * pivot_z611 + (7) * pivot_z3212 + (3/4) * pivot_z3221 + pivot_z2411 + (91/2) * pivot_z3311 + (-243/44) * pivot_z4121 + (-167/60) * pivot_z4211 + (88/39) * pivot_z62 + (7/4) * pivot_z23111 + (28) * pivot_z22121 + (-13) * pivot_z31211 + (295/192) * pivot_z32111

private theorem pivot_z311111 : (-2) * (Z [3,1,1,1,1,1] : ℂ) = (-12/35) * (Z [2] : ℂ)^4 + (8/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (4/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := raw8_44
  linear_combination e + pivot_z3113 + (15/14) * pivot_z31112 + (-1) * pivot_z22112 + (-1) * pivot_z314 + pivot_z3122 + (-1/14) * pivot_z31121 + (-15/28) * pivot_z3131 + (5) * pivot_z22211 + pivot_z4112 + (1/4) * pivot_z431 + (1/6) * pivot_z71 + (-16/21) * pivot_z53 + (167/49) * pivot_z44 + (-17/35) * pivot_z422 + (-29/14) * pivot_z341 + (-13/140) * pivot_z611 + (-71/14) * pivot_z3212 + (-1) * pivot_z3221 + (-1) * pivot_z2411 + (-683/14) * pivot_z3311 + (2053/308) * pivot_z4121 + (2789/840) * pivot_z4211 + (-139/84) * pivot_z62 + (-111/112) * pivot_z23111 + (-121/5) * pivot_z22121 + (47/5) * pivot_z31211 + (-103/96) * pivot_z32111 + (2) * pivot_z221111

theorem value_z311111 : (Z [3,1,1,1,1,1] : ℂ) = (6/35) * (Z [2] : ℂ)^4 + (-4/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := pivot_z311111
  linear_combination (-1/2) * e

theorem value_z221111 : (Z [2,2,1,1,1,1] : ℂ) = (-2222/4725) * (Z [2] : ℂ)^4 + (32/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (20/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (4/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z221111
  rw [value_z311111] at e
  linear_combination (16/27) * e

theorem value_z32111 : (Z [3,2,1,1,1] : ℂ) = (-5189/4725) * (Z [2] : ℂ)^4 + (71/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (56/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (7/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z32111
  rw [value_z221111, value_z311111] at e
  linear_combination (5/192) * e

theorem value_z31211 : (Z [3,1,2,1,1] : ℂ) = (4748/4725) * (Z [2] : ℂ)^4 + (-121/54) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-62/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-25/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z31211
  rw [value_z221111, value_z311111, value_z32111] at e
  linear_combination (-1) * e

theorem value_z22121 : (Z [2,2,1,2,1] : ℂ) = (4348/4725) * (Z [2] : ℂ)^4 + (-101/54) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-73/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (13/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z22121
  rw [value_z221111, value_z311111, value_z31211, value_z32111] at e
  linear_combination (-112/5) * e

theorem value_z23111 : (Z [2,3,1,1,1] : ℂ) = (131/675) * (Z [2] : ℂ)^4 + (-37/54) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (7/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-4/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z23111
  rw [value_z22121, value_z31211, value_z32111] at e
  linear_combination (-1/8) * e

theorem value_z62 : (Z [6,2] : ℂ) = (-2222/4725) * (Z [2] : ℂ)^4 + (32/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (20/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (4/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z62
  linear_combination (5/117) * e

theorem value_z4211 : (Z [4,2,1,1] : ℂ) = (-11477/12600) * (Z [2] : ℂ)^4 + (2) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (20/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (2/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z4211
  rw [value_z62] at e
  linear_combination (11/120) * e

theorem value_z4121 : (Z [4,1,2,1] : ℂ) = (587/12600) * (Z [2] : ℂ)^4 + (-1/6) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (1/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-5/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z4121
  rw [value_z4211, value_z62] at e
  linear_combination (-4/11) * e

theorem value_z3311 : (Z [3,3,1,1] : ℂ) = (587/12600) * (Z [2] : ℂ)^4 + (-1/6) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (1/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-5/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z3311
  rw [value_z4121, value_z4211, value_z62] at e
  linear_combination (4) * e

theorem value_z2411 : (Z [2,4,1,1] : ℂ) = (-601/12600) * (Z [2] : ℂ)^4 + (1/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (4/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z2411
  rw [value_z3311, value_z4121, value_z4211, value_z62] at e
  linear_combination e

theorem value_z3221 : (Z [3,2,2,1] : ℂ) = (6329/4200) * (Z [2] : ℂ)^4 + (-3) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-14/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (4/3) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z3221
  rw [value_z3311, value_z4121, value_z4211] at e
  linear_combination (-1/4) * e

theorem value_z3212 : (Z [3,2,1,2] : ℂ) = (-1811/4200) * (Z [2] : ℂ)^4 + (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-1) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z3212
  rw [value_z3311, value_z62] at e
  linear_combination (-1) * e

theorem value_z611 : (Z [6,1,1] : ℂ) = (61/175) * (Z [2] : ℂ)^4 + (-5/6) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := pivot_z611
  linear_combination (1/10) * e

theorem value_z521 : (Z [5,2,1] : ℂ) = (-5189/4725) * (Z [2] : ℂ)^4 + (71/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (56/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (7/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z521
  rw [value_z611, value_z62] at e
  linear_combination e

theorem value_z341 : (Z [3,4,1] : ℂ) = (-1768/1575) * (Z [2] : ℂ)^4 + (22/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (25/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (5/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z341
  rw [value_z62] at e
  linear_combination (-1) * e

theorem value_z422 : (Z [4,2,2] : ℂ) = (32/105) * (Z [2] : ℂ)^4 + (-5/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-10/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (2/3) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z422
  linear_combination (4/15) * e

theorem value_z44 : (Z [4,4] : ℂ) = (2/175) * (Z [2] : ℂ)^4 := by
  have e := pivot_z44
  linear_combination (-3/14) * e

theorem value_z53 : (Z [5,3] : ℂ) = (1586/4725) * (Z [2] : ℂ)^4 + (-20/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-20/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-10/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z53
  rw [value_z44, value_z62] at e
  linear_combination e

theorem value_z71 : (Z [7,1] : ℂ) = (6/35) * (Z [2] : ℂ)^4 + (-4/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := pivot_z71
  rw [value_z44, value_z53, value_z62] at e
  linear_combination (1/12) * e

theorem value_z431 : (Z [4,3,1] : ℂ) = (4748/4725) * (Z [2] : ℂ)^4 + (-121/54) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-62/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-25/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z431
  rw [value_z422, value_z44, value_z53, value_z62] at e
  linear_combination (1/4) * e

theorem value_z2231 : (Z [2,2,3,1] : ℂ) = (-451/600) * (Z [2] : ℂ)^4 + (3/2) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (7/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-2/3) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z2231
  rw [value_z3221, value_z3311, value_z341, value_z431, value_z53, value_z611, value_z62] at e
  linear_combination e

theorem value_z4112 : (Z [4,1,1,2] : ℂ) = (-601/12600) * (Z [2] : ℂ)^4 + (1/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (4/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z4112
  rw [value_z2411, value_z341, value_z4121, value_z4211, value_z44, value_z611, value_z71] at e
  linear_combination e

theorem value_z2213 : (Z [2,2,1,3] : ℂ) = (37/1400) * (Z [2] : ℂ)^4 + (1/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-1) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z2213
  rw [value_z2231, value_z341, value_z422, value_z44, value_z521, value_z62, value_z71] at e
  linear_combination (-1) * e

theorem value_z251 : (Z [2,5,1] : ℂ) = (2686/4725) * (Z [2] : ℂ)^4 + (-34/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-37/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (7/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z251
  rw [value_z422, value_z44, value_z53, value_z62, value_z71] at e
  linear_combination (-1) * e

theorem value_z22211 : (Z [2,2,2,1,1] : ℂ) = (32/105) * (Z [2] : ℂ)^4 + (-5/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-10/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (2/3) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z22211
  rw [value_z31211, value_z32111, value_z3212, value_z3221, value_z3311, value_z4211] at e
  linear_combination e

theorem value_z3131 : (Z [3,1,3,1] : ℂ) = (1/1400) * (Z [2] : ℂ)^4 := by
  have e := pivot_z3131
  rw [value_z3311, value_z341, value_z53, value_z611, value_z62] at e
  linear_combination (1/2) * e

theorem value_z2321 : (Z [2,3,2,1] : ℂ) = (-1811/4200) * (Z [2] : ℂ)^4 + (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-1) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z2321
  rw [value_z3212, value_z3221, value_z3311, value_z4121, value_z4211] at e
  linear_combination e

theorem value_z31121 : (Z [3,1,1,2,1] : ℂ) = (-1768/1575) * (Z [2] : ℂ)^4 + (22/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (25/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (5/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z31121
  rw [value_z22121, value_z31211, value_z3131, value_z3212, value_z4121, value_z422, value_z44] at e
  linear_combination e

theorem value_z512 : (Z [5,1,2] : ℂ) = (131/675) * (Z [2] : ℂ)^4 + (-37/54) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (7/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-4/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z512
  rw [value_z251, value_z521, value_z53, value_z71] at e
  linear_combination e

theorem value_z413 : (Z [4,1,3] : ℂ) = (-44/675) * (Z [2] : ℂ)^4 + (7/54) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (5/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (10/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z413
  rw [value_z341, value_z431, value_z44, value_z71] at e
  linear_combination e

theorem value_z2312 : (Z [2,3,1,2] : ℂ) = (3637/4200) * (Z [2] : ℂ)^4 + (-2) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (2) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z2312
  rw [value_z2231, value_z2321, value_z251, value_z431] at e
  linear_combination e

theorem value_z3122 : (Z [3,1,2,2] : ℂ) = (-451/600) * (Z [2] : ℂ)^4 + (3/2) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (7/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-2/3) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z3122
  rw [value_z3212, value_z3221, value_z422, value_z44] at e
  linear_combination e

theorem value_z332 : (Z [3,3,2] : ℂ) = (4348/4725) * (Z [2] : ℂ)^4 + (-101/54) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-73/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (13/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z332
  rw [value_z53, value_z62] at e
  linear_combination (1/2) * e

theorem value_z323 : (Z [3,2,3] : ℂ) = (-848/945) * (Z [2] : ℂ)^4 + (52/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (67/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-40/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z323
  rw [value_z44, value_z53, value_z62] at e
  linear_combination e

theorem value_z314 : (Z [3,1,4] : ℂ) = (241/525) * (Z [2] : ℂ)^4 + (-17/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-11/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := pivot_z314
  rw [value_z341, value_z431, value_z44, value_z53, value_z71] at e
  linear_combination e

theorem value_z22112 : (Z [2,2,1,1,2] : ℂ) = (-2152/4725) * (Z [2] : ℂ)^4 + (25/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (40/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-40/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z22112
  rw [value_z22121, value_z22211, value_z23111, value_z31211, value_z32111] at e
  linear_combination e

theorem value_z21311 : (Z [2,1,3,1,1] : ℂ) = (-44/675) * (Z [2] : ℂ)^4 + (7/54) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (5/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (10/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z21311
  rw [value_z22211, value_z23111, value_z2312, value_z2321, value_z2411, value_z3311] at e
  linear_combination e

theorem value_z21221 : (Z [2,1,2,2,1] : ℂ) = (-848/945) * (Z [2] : ℂ)^4 + (52/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (67/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-40/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z21221
  rw [value_z22121, value_z22211, value_z2231, value_z2321, value_z3221, value_z44] at e
  linear_combination e

theorem value_z21212 : (Z [2,1,2,1,2] : ℂ) = (Z [2,3,3] : ℂ) := by
  have e := pivot_z21212
  rw [value_z22112, value_z22121, value_z2213, value_z2312, value_z3212, value_z44] at e
  linear_combination e

theorem value_z212111 : (Z [2,1,2,1,1,1] : ℂ) = (1586/4725) * (Z [2] : ℂ)^4 + (-20/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-20/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-10/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z212111
  rw [value_z221111, value_z22112, value_z22121, value_z22211, value_z23111, value_z32111] at e
  linear_combination e

theorem value_z31112 : (Z [3,1,1,1,2] : ℂ) = (2686/4725) * (Z [2] : ℂ)^4 + (-34/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-37/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (7/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z31112
  rw [value_z221111, value_z23111, value_z311111, value_z31121, value_z31211, value_z32111] at e
  linear_combination (-15/14) * e

theorem value_z2222 : (Z [2,2,2,2] : ℂ) = (1/280) * (Z [2] : ℂ)^4 := by
  have e := pivot_z2222
  rw [value_z44] at e
  linear_combination (-1/8) * e

theorem value_z242 : (Z [2,4,2] : ℂ) = (-2152/4725) * (Z [2] : ℂ)^4 + (25/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (40/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-40/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z242
  rw [value_z422, value_z44, value_z62] at e
  linear_combination e

theorem value_z5111 : (Z [5,1,1,1] : ℂ) = (499/1400) * (Z [2] : ℂ)^4 + (-7/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-8/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := pivot_z5111
  rw [value_z2411, value_z3311, value_z4112, value_z4121, value_z4211] at e
  linear_combination (1/16) * e

theorem value_z3113 : (Z [3,1,1,3] : ℂ) = (557/2520) * (Z [2] : ℂ)^4 + (-4/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (5/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z3113
  rw [value_z3131, value_z314, value_z3311, value_z341, value_z611] at e
  linear_combination e

theorem value_z215 : (Z [2,1,5] : ℂ) = (-961/4725) * (Z [2] : ℂ)^4 + (19/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (13/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-10/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z215
  rw [value_z251, value_z44, value_z521, value_z62, value_z71] at e
  linear_combination e

theorem value_z2132 : (Z [2,1,3,2] : ℂ) = (37/1400) * (Z [2] : ℂ)^4 + (1/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-1) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z2132
  rw [value_z2222, value_z2312, value_z2321, value_z242, value_z332] at e
  linear_combination e

theorem value_z2141 : (Z [2,1,4,1] : ℂ) = (557/2520) * (Z [2] : ℂ)^4 + (-4/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (5/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z2141
  rw [value_z2231, value_z2321, value_z2411, value_z242, value_z251, value_z341] at e
  linear_combination e

theorem value_z21131 : (Z [2,1,1,3,1] : ℂ) = (241/525) * (Z [2] : ℂ)^4 + (-17/18) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-11/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := pivot_z21131
  rw [value_z21221, value_z21311, value_z2132, value_z2141, value_z2231, value_z3131] at e
  linear_combination e

theorem value_z224 : (Z [2,2,4] : ℂ) = (121/675) * (Z [2] : ℂ)^4 + (-10/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-10/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (22/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z224
  rw [value_z2222, value_z242, value_z422] at e
  linear_combination e

theorem value_z41111 : (Z [4,1,1,1,1] : ℂ) = (61/175) * (Z [2] : ℂ)^4 + (-5/6) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/3) * (Z [3] : ℂ) * (Z [2,3] : ℂ) := by
  have e := pivot_z41111
  rw [value_z23111, value_z31112, value_z31121, value_z31211, value_z32111] at e
  linear_combination (1/15) * e

theorem value_z35 : (Z [3,5] : ℂ) = (-2234/4725) * (Z [2] : ℂ)^4 + (32/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (26/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (10/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z35
  rw [value_z44, value_z53] at e
  linear_combination e

theorem value_z2123 : (Z [2,1,2,3] : ℂ) = (1/280) * (Z [2] : ℂ)^4 + (2) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z2123
  rw [value_z2132, value_z215, value_z2213, value_z413] at e
  linear_combination e

theorem value_z211211 : (Z [2,1,1,2,1,1] : ℂ) = (2/175) * (Z [2] : ℂ)^4 := by
  have e := pivot_z211211
  rw [value_z212111, value_z221111, value_z311111] at e
  linear_combination (1/2) * e

theorem value_z211121 : (Z [2,1,1,1,2,1] : ℂ) = (-2234/4725) * (Z [2] : ℂ)^4 + (32/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (26/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (10/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z211121
  rw [value_z211211, value_z212111, value_z221111, value_z311111] at e
  linear_combination e

theorem value_z26 : (Z [2,6] : ℂ) = (2654/4725) * (Z [2] : ℂ)^4 + (-32/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-20/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-4/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z26
  rw [value_z44, value_z62] at e
  linear_combination e

theorem value_z2114 : (Z [2,1,1,4] : ℂ) = (331/1800) * (Z [2] : ℂ)^4 + (-2/9) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-2/9) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-10/9) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z2114
  rw [value_z2123, value_z2132, value_z2141, value_z215, value_z224, value_z314] at e
  linear_combination e

theorem value_z21122 : (Z [2,1,1,2,2] : ℂ) = (121/675) * (Z [2] : ℂ)^4 + (-10/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-10/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (22/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z21122
  rw [value_z21212, value_z21221, value_z2123, value_z2132, value_z2222, value_z3122] at e
  linear_combination e

theorem value_z21113 : (Z [2,1,1,1,3] : ℂ) = (-961/4725) * (Z [2] : ℂ)^4 + (19/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (13/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-10/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z21113
  rw [value_z21122, value_z21131, value_z2114, value_z2123, value_z2213, value_z3113] at e
  linear_combination e

theorem value_z211112 : (Z [2,1,1,1,1,2] : ℂ) = (2654/4725) * (Z [2] : ℂ)^4 + (-32/27) * (Z [2] : ℂ) * (Z [3] : ℂ)^2 + (-20/27) * (Z [3] : ℂ) * (Z [2,3] : ℂ) + (-4/27) * (Z [2,3,3] : ℂ) := by
  have e := pivot_z211112
  rw [value_z211121, value_z211211, value_z212111, value_z221111, value_z311111] at e
  linear_combination e

theorem value_z8 : (Z [8] : ℂ) = (24/175) * (Z [2] : ℂ)^4 := by
  have e := pivot_z8
  rw [value_z44] at e
  linear_combination e

theorem value_z2111111 : (Z [2,1,1,1,1,1,1] : ℂ) = (24/175) * (Z [2] : ℂ)^4 := by
  have e := pivot_z2111111
  rw [value_z211112, value_z211121, value_z211211, value_z212111, value_z221111, value_z311111] at e
  linear_combination e

end PeriodFactor.Harmonic.Table
