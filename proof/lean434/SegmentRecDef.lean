import PeriodFactor.Endpoint

/-! Recursive integrals for words read in increasing order of parameters. -/
noncomputable section
namespace PeriodFactor.Numbers
open MeasureTheory

/-- The empty word contributes one. The final letter supplies the outer differential. -/
def segmentRec : {d : ℕ} → (Fin d → ℂ) → ℝ → ℂ
  | 0, _, _ => 1
  | d+1, w, x => ∫ t in (0:ℝ)..x, ((t:ℂ) - w (Fin.last d))⁻¹ *
      segmentRec (w ∘ Fin.castSucc) t

@[simp] theorem segmentRec_zero (w : Fin 0 → ℂ) (x : ℝ) : segmentRec w x = 1 := by
  rw [segmentRec]

theorem segmentRec_succ {d : ℕ} (w : Fin (d+1) → ℂ) (x : ℝ) :
    segmentRec w x = ∫ t in (0:ℝ)..x, ((t:ℂ) - w (Fin.last d))⁻¹ *
      segmentRec (w ∘ Fin.castSucc) t := by
  rw [segmentRec]

end PeriodFactor.Numbers
