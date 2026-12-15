module

public import PeriodFactor.Numbers
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section


/-!
# Recovering a simple pole by integration on a vertical segment

For a nonzero imaginary component, the segment lies wholly on one side of
the real axis. Its lower endpoint is rational. For a real pole an auxiliary
interval of length one represents the original expression as a constant.
-/
noncomputable section

namespace PeriodFactor.Numbers.Vertical
open Complex Set

def lower (c : ℝ) : ℚ :=
  if c = 0 then 1 else
    if h : 0 < c then (exists_rat_btwn h).choose else (exists_rat_lt c).choose

def upper (c : ℝ) : ℝ := if c = 0 then 2 else c

def top (c x : ℝ) : ℂ := if c = 0 then 1 else (x : ℂ) - (lower c : ℂ) * I

def bot (c x t : ℝ) : ℂ :=
  if c = 0 then (x : ℂ) else ((x : ℂ) - (t : ℂ) * I) ^ 2

theorem span_pos (c : ℝ) : (lower c : ℝ) < upper c := by
  by_cases hc : c = 0
  · simp [lower, upper, hc]
  rw [lower, upper, if_neg hc, if_neg hc]
  split
  · rename_i h
    exact (exists_rat_btwn h).choose_spec.2
  · exact (exists_rat_lt c).choose_spec

theorem vertical_nz {c t : ℝ} (hc : c ≠ 0) (ht : t ∈ Icc (lower c : ℝ) (upper c)) (x : ℝ) :
    (x : ℂ) - (t : ℂ) * I ≠ 0 := by
  have ht' : t ≠ 0 := by
    rcases lt_or_gt_of_ne hc with h | h
    · exact (ht.2.trans_lt (by simpa [upper, hc] using h : upper c < 0)).ne
    · apply ne_of_gt
      refine lt_of_lt_of_le ?_ ht.1
      rw [lower, if_neg hc, dif_pos h]
      exact (exists_rat_btwn h).choose_spec.1
  intro hx
  have he := congrArg Complex.im hx
  simp [ht'] at he

theorem vertical (c x : ℝ) :
    (∫ t in Ioc (lower c : ℝ) (upper c), top c x / bot c x t) =
      ((upper c : ℂ) - (lower c : ℂ)) * ((x : ℂ) - (c : ℂ) * I)⁻¹ := by
  rw [← intervalIntegral.integral_of_le (span_pos c).le]
  by_cases hc : c = 0
  · subst c
    simp [top, bot, intervalIntegral.integral_const, real_smul]
  let f : ℝ → ℂ := fun t => ((t : ℂ) - (lower c : ℂ)) / ((x : ℂ) - (t : ℂ) * I)
  let g : ℝ → ℂ := fun t => top c x / bot c x t
  have hd : ∀ t ∈ uIcc (lower c : ℝ) (upper c), HasDerivAt f (g t) t := by
    intro t ht
    rw [uIcc_of_le (span_pos c).le] at ht
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have der := (h.sub_const (lower c : ℂ)).div
      ((h.mul_const I).const_sub (x : ℂ)) (vertical_nz hc ht x)
    simp only [g, top, bot, if_neg hc]
    convert der using 1
    ring
  have hi : IntervalIntegrable g MeasureTheory.volume (lower c : ℝ) (upper c) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (span_pos c).le
    simp only [g, bot, if_neg hc]
    exact continuousOn_const.div₀ (by fun_prop)
      (fun _ ht => pow_ne_zero _ (vertical_nz hc ht x))
  change (∫ t in (lower c : ℝ)..upper c, g t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [f, upper, hc, div_eq_mul_inv]

end PeriodFactor.Numbers.Vertical
