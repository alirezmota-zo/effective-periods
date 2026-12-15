import PeriodFactor.HarmonicGaps
import PeriodFactor.HarmonicPassage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Strict comparisons for the weight-eight triple sum

Bounding the innermost sum by its number of terms gives the same
telescoping majorant for the two outer increments, namely n / (n+1)^3.
-/
noncomputable section
namespace PeriodFactor.Harmonic
open Filter

private theorem partial_bounds (n : ℕ) :
    H [3] n ≤ n ∧ H [3,3] n ≤ n / (n+1:ℝ) ∧ H [2,3,3] n ≤ n / (n+1:ℝ) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    have step : n / (n+1:ℝ) + n / (n+1:ℝ)^3 ≤ (n+1:ℝ) / (n+1+1:ℝ) := by
      field_simp
      linarith
    simp only [H_succ,A_succ,H_nil,Nat.cast_succ]
    refine ⟨add_le_add h₁ ?_, (add_le_add h₂
      (div_le_div_of_nonneg_right h₁ (by positivity))).trans step, ?_⟩
    · exact div_le_self zero_le_one (one_le_pow₀ (by simp))
    · refine LE.le.trans (add_le_add h₃
        (div_le_div_of_nonneg_right h₂ (by positivity))) ?_
      rw [div_div,← pow_succ']
      exact step

theorem Z332_le_one : Z [2,3,3] ≤ 1 := by
  apply le_of_tendsto (H_tendsto (summable_A (good_adm (by decide))))
  exact Eventually.of_forall fun n => (partial_bounds n).2.2.trans
    (div_le_one_of_le₀ (by simp) (by positivity))

private theorem one_lt_Z_single {a : ℕ} (ha : 1 < a) : 1 < Z [a] := by
  have hadm : Adm [a] := good_adm (by simp [good,ha])
  apply lt_of_lt_of_le _ (H_le_Z (summable_A hadm) 2)
  rw [show (2:ℕ) = 1+1 from rfl,H_succ,H_succ,A_succ,A_succ,H_nil,H_nil]
  simp [show H [a] 0 = 0 by simp [H]]

theorem Z332_lt_three : Z [2,3,3] < Z [3] :=
  Z332_le_one.trans_lt (one_lt_Z_single (by decide))

theorem Z332_lt_five : Z [2,3,3] < Z [5] :=
  Z332_le_one.trans_lt (one_lt_Z_single (by decide))

private theorem triple_coeff_lt (n : ℕ) : A [2,3,3] (n+2) < A [2,3] (n+2) := by
  have hlo : 1 ≤ H [3] (n+1) := by
    induction n with
    | zero => simp [H_succ,A_succ,show H [3] 0 = 0 by simp [H]]
    | succ n ih => rw [H_succ]; exact ih.trans (le_add_of_nonneg_right (A_nonneg _ _))
  rw [A_succ,A_succ]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact lt_of_lt_of_le ((partial_bounds (n+1)).2.1.trans_lt
    ((div_lt_one (by positivity)).mpr (by simp))) hlo

theorem Z332_lt_32 : Z [2,3,3] < Z [2,3] := by
  unfold Z
  refine Summable.tsum_lt_tsum ?_ (triple_coeff_lt 0)
    (summable_A (good_adm (by decide))) (summable_A (good_adm (by decide)))
  rintro (_ | _ | n)
  · simp
  · simp [A_succ,H]
  · exact (triple_coeff_lt n).le

end PeriodFactor.Harmonic
