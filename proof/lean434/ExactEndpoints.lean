import FirstPole
import ReversePole
import OnePath
import NormalizedSegments

/-! # A sharp convergence criterion for all segment words and weight-one reduction -/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory

variable {d : ℕ}

theorem unit_integrable_iff {w : Fin (d+1) → ℂ} (hu : unitWord w) :
    IntegrableOn (segmentKernel 0 1 w) (simplex (d+1) 0 1) ↔ allowedEnds w :=
  ⟨fun hi => ⟨first_pole_ne hu.2 hi,last_pole_ne first_pole_ne hu.2 hi⟩,
   fun h => h.integrable hu⟩

theorem segment_integrable_iff {a b : ℂ} (hab : a ≠ b)
    {w : Fin (d+1) → ℂ} (hn : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w i) :
    IntegrableOn (segmentKernel a b w) (simplex (d+1) 0 1) ↔
      w 0 ≠ a ∧ w (Fin.last d) ≠ b := by
  refine ⟨fun hi => ?_,fun h => segment_endpoint_integrable hab hn h.1.symm h.2.symm⟩
  have hba := sub_ne_zero.mpr hab.symm
  rw [normalize_kernel hab] at hi
  have H : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, (t:ℂ) ≠ normalizeLetters a b w i := by
    intro i t ht he
    apply hn i t ht
    rw [(eq_div_iff hba).mp he,add_sub_cancel]
  constructor
  · intro e
    apply first_pole_ne H hi
    simp [normalizeLetters,e]
  intro e
  apply last_pole_ne first_pole_ne H hi
  simp [normalizeLetters,e,hba]

theorem segmentsAt_admissible (z : ℂ) : z ∈ segmentsAt (d+1) ↔
    ∃ w : Fin (d+1) → ℂ, unitWord w ∧ allowedEnds w ∧ z = segmentValue 0 1 w := by
  rw [segmentsAt_unit]
  constructor
  · rintro ⟨w,h,hi,hz⟩
    exact ⟨w,h,(unit_integrable_iff h).mp hi,hz⟩
  · rintro ⟨w,h,he,hz⟩
    exact ⟨w,h,(unit_integrable_iff h).mpr he,hz⟩

theorem segment_one_log {z : ℂ} (hz : z ∈ segmentsAt 1) :
    IsAlgebraic ℚ (Complex.exp z) := by
  obtain ⟨w,h,he,rfl⟩ := (segmentsAt_admissible (d := 0) z).mp hz
  exact exp_segment_one h.1 h.2 he.1 he.2

end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.segment_integrable_iff
#print axioms PeriodFactor.Numbers.segmentsAt_admissible
#print axioms PeriodFactor.Numbers.segment_one_log
