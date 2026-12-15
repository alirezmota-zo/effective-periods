import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weight eight in the increasing-index convention

The equations below are explicit hypotheses. This file verifies the
linear certificate and both algebraic substitutions. The generator
gen-eight.py independently expands the finite words and checks every
integer coefficient. It requires no numerical period data.
-/
namespace PeriodFactor.WeightEight
noncomputable section
variable (Z : List ℕ → ℂ)

def lower : ℂ :=
  900 * Z [1,3] * Z [4] +
  (-600) * Z [3] * Z [5] +
  (-150) * Z [2] * Z [4,2] +
  756 * Z [2] * Z [6] +
  150 * Z [2] * Z [2,4] +
  (-600) * Z [1,2] * Z [5] +
  (-300) * Z [3] * Z [1,4] +
  600 * Z [2] * Z [1,5] +
  60 * Z [4] * Z [4] +
  200 * Z [2] * Z [3,3]

set_option maxHeartbeats 4000000 in
theorem certificate
    (h1 : Z [4,2,2] + Z [4,1,3] + Z [3,2,3] + Z [2,3,3] + Z [1,4,3] + (-1) * Z [5,3] + (-1) * Z [4,4] = 0)
    (h2 : Z [4,1,3] + Z [1,4,3] + Z [5,3] + Z [1,3,4] + Z [1,7] = Z [1,3] * Z [4])
    (h3 : Z [5,3] + Z [3,5] + Z [8] = Z [3] * Z [5])
    (h4 : Z [5,3] + 3 * Z [4,4] + 7 * Z [3,5] + 15 * Z [2,6] + 30 * Z [1,7] = Z [3] * Z [5])
    (h5 : 2 * Z [4,2,2] + Z [2,4,2] + Z [6,2] + Z [4,4] = Z [2] * Z [4,2])
    (h6 : Z [6,2] + Z [2,6] + Z [8] = Z [2] * Z [6])
    (h7 : Z [2,4,2] + 2 * Z [2,2,4] + Z [4,4] + Z [2,6] = Z [2] * Z [2,4])
    (h8 : Z [5,1,2] + Z [4,2,2] + Z [3,3,2] + Z [2,4,2] + Z [1,5,2] + (-1) * Z [6,2] + (-1) * Z [5,3] = 0)
    (h9 : Z [5,1,2] + Z [4,2,2] + Z [3,3,2] + Z [2,4,2] + 2 * Z [1,5,2] + 2 * Z [4,1,3] + 2 * Z [3,2,3] + 2 * Z [2,3,3] + 4 * Z [1,4,3] + 3 * Z [3,1,4] + 3 * Z [2,2,4] + 6 * Z [1,3,4] + 4 * Z [2,1,5] + 9 * Z [1,2,5] + 15 * Z [1,1,6] = Z [1,2] * Z [5])
    (h10 : Z [4,1,3] + Z [3,2,3] + Z [2,3,3] + 2 * Z [1,4,3] + 3 * Z [3,1,4] + 3 * Z [2,2,4] + 7 * Z [1,3,4] + 6 * Z [2,1,5] + 16 * Z [1,2,5] + 30 * Z [1,1,6] = Z [1,3] * Z [4])
    (h11 : Z [1,4,3] + Z [3,1,4] + Z [1,3,4] + Z [4,4] + Z [1,7] = Z [3] * Z [1,4])
    (h12 : Z [1,5,2] + Z [2,1,5] + Z [1,2,5] + Z [3,5] + Z [1,7] = Z [2] * Z [1,5])
    (h13 : 2 * Z [4,4] + 8 * Z [3,5] + 20 * Z [2,6] + 40 * Z [1,7] = Z [4] * Z [4])
    (h14 : Z [3,3,2] + 3 * Z [3,2,3] + 3 * Z [2,3,3] + 6 * Z [1,4,3] + 6 * Z [3,1,4] + 3 * Z [2,2,4] + 6 * Z [1,3,4] = Z [2] * Z [3,3])
    (h15 : Z [6,2] + Z [5,3] + Z [4,4] + Z [3,5] + Z [2,6] + Z [1,7] + (-1) * Z [8] = 0)
    (h16 : Z [6,2] + 2 * Z [5,3] + 3 * Z [4,4] + 4 * Z [3,5] + 6 * Z [2,6] + 12 * Z [1,7] = Z [2] * Z [6]) :
    200 * Z [3,3,2] + 540 * Z [3,5] = lower Z := by
  unfold lower
  linear_combination 300 * h1 + 600 * h2 + (-309) * h3 + (-291) * h4 + (-150) * h5 + 303 * h6 + 150 * h7 + 600 * h8 + (-600) * h9 + 300 * h10 + (-300) * h11 + 600 * h12 + 60 * h13 + 200 * h14 + (-6) * h15 + 453 * h16

theorem substitutions (h : 200 * Z [3,3,2] + 540 * Z [3,5] = lower Z) :
    Z [3,3,2] = (lower Z - 540 * Z [3,5]) / 200 ∧
    Z [3,5] = (lower Z - 200 * Z [3,3,2]) / 540 := by
  constructor
  · linear_combination h / 200
  · linear_combination h / 540

end
end PeriodFactor.WeightEight
