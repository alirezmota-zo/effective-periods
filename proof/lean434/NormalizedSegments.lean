import PeriodFactor.Endpoint
import PeriodFactor.HarmonicFrame

/-! # The full space of segment generators on the fixed unit interval -/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory

variable {d : ℕ}

def unitWord (w : Fin d → ℂ) : Prop :=
  (∀ i, IsAlgebraic ℚ (w i)) ∧ (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t : ℂ) ≠ w i)

def normalizeLetters (a b : ℂ) (w : Fin d → ℂ) : Fin d → ℂ :=
  fun i => (w i - a) / (b - a)

theorem normalize_kernel {a b : ℂ} (hab : a ≠ b) (w : Fin d → ℂ) :
    segmentKernel a b w = segmentKernel 0 1 (normalizeLetters a b w) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  funext x
  unfold segmentKernel
  apply Finset.prod_congr rfl
  intro i _
  simp only [sub_zero,mul_one,zero_add,one_div,normalizeLetters]
  conv_rhs => rw [← mul_div_cancel_right₀ (x i : ℂ) hba, ← sub_div, inv_div]
  congr 1
  ring

theorem normalize_word {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (hab : a ≠ b) {w : Fin d → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i))
    (hn : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w i) :
    unitWord (normalizeLetters a b w) := by
  refine ⟨fun i => ?_,fun i t ht he => ?_⟩
  · rw [normalizeLetters,div_eq_mul_inv]
    exact ((hw i).sub ha).mul (hb.sub ha).inv
  · apply hn i t ht
    rw [(eq_div_iff (sub_ne_zero.mpr hab.symm)).mp he,add_sub_cancel]

theorem segmentsAt_unit (z : ℂ) : z ∈ segmentsAt d ↔
    ∃ w : Fin d → ℂ, unitWord w ∧ IntegrableOn (segmentKernel 0 1 w) (simplex d 0 1) ∧
      z = segmentValue 0 1 w := by
  constructor
  · rintro ⟨a,b,w,ha,hb,hab,hw,hn,hi,rfl⟩
    rw [normalize_kernel hab] at hi
    refine ⟨_,normalize_word ha hb hab hw hn,hi,?_⟩
    rw [segmentValue,segmentValue,normalize_kernel hab]
  · rintro ⟨w,⟨hw,hn⟩,hi,rfl⟩
    exact ⟨0,1,w,isAlgebraic_zero,isAlgebraic_one,zero_ne_one,hw,by simpa using hn,hi,rfl⟩

def allowedEnds (w : Fin (d+1) → ℂ) : Prop := w 0 ≠ 0 ∧ w (Fin.last d) ≠ 1

theorem allowedEnds.integrable {w : Fin (d+1) → ℂ} (h : allowedEnds w) (hu : unitWord w) :
    IntegrableOn (segmentKernel 0 1 w) (simplex (d+1) 0 1) :=
  segment_endpoint_integrable zero_ne_one (by simpa using hu.2) h.1.symm h.2.symm

end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.segmentsAt_unit
#print axioms PeriodFactor.Numbers.allowedEnds.integrable
