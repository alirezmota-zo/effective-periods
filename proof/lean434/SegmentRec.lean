import SegmentRecDef

/-!
# Fubini recursion for convergent segment integrals

Splitting off the last coordinate sends a simplex to a family of smaller
simplices. Integrability of the original function gives integrability of
almost every slice. This suffices for the recursion even if a prefix integral
is singular at the upper endpoint.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MeasureTheory Set
variable {d : ℕ}

namespace SegmentSlices

theorem snoc_mem {a b t : ℝ} {y : Fin d → ℝ} :
    Fin.snoc y t ∈ simplex (d+1) a b ↔ t ∈ Ioo a b ∧ y ∈ simplex d a t := by
  constructor
  · intro h
    have ht := h.1 (Fin.last d)
    rw [Fin.snoc_last] at ht
    refine ⟨ht,fun i => ?_,?_⟩
    · have hi := h.1 i.castSucc
      have hi' := h.2 (Fin.castSucc_lt_last i)
      rw [Fin.snoc_castSucc] at hi
      rw [Fin.snoc_castSucc,Fin.snoc_last] at hi'
      exact ⟨hi.1,hi'⟩
    · intro i j hij
      have h' := h.2 (Fin.castSucc_lt_castSucc_iff.mpr hij)
      rwa [Fin.snoc_castSucc,Fin.snoc_castSucc] at h'
  · rintro ⟨ht,hy⟩
    constructor
    · intro i
      cases i using Fin.lastCases with
      | last => rwa [Fin.snoc_last]
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact ⟨(hy.1 i).1,(hy.1 i).2.trans ht.2⟩
    · intro i j hij
      cases i using Fin.lastCases with
      | last => exact False.elim (not_lt.mpr (Fin.le_last _) hij)
      | cast i =>
        rw [Fin.snoc_castSucc]
        cases j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          exact (hy.1 i).2
        | cast j =>
          rw [Fin.snoc_castSucc]
          exact hy.2 (Fin.castSucc_lt_castSucc_iff.mp hij)

def slice (w : Fin (d+1) → ℂ) (a b : ℝ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (simplex (d+1) a b).indicator (segmentKernel 0 1 w) (Fin.snoc z.2 z.1)

def outer (w : Fin (d+1) → ℂ) (a t : ℝ) : ℂ :=
  ((t:ℂ) - w (Fin.last d))⁻¹ *
    ∫ y in simplex d a t, segmentKernel 0 1 (w ∘ Fin.castSucc) y

variable {w : Fin (d+1) → ℂ} {a b : ℝ}

theorem split (hi : IntegrableOn (segmentKernel 0 1 w) (simplex (d+1) a b)) :
    Integrable (slice w a b) (volume.prod volume) ∧
      (∫ z, slice w a b z ∂(volume.prod volume)) =
        ∫ z in simplex (d+1) a b, segmentKernel 0 1 w z := by
  let f := (simplex (d+1) a b).indicator (segmentKernel 0 1 w)
  have hf : Integrable f := (integrable_indicator_iff (Vertical.measurable_simplex _ _)).mpr hi
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (Fin.last d)).symm
  have hs : slice w a b = fun z : ℝ × (Fin d → ℝ) =>
      f (@Fin.insertNth d (fun _ => ℝ) (Fin.last d) z.1 z.2) := by
    funext z
    rw [Fin.insertNth_last']
    rfl
  rw [hs]
  refine ⟨hp.integrable_comp_of_integrable hf,?_⟩
  exact (hp.integral_comp' f).trans (integral_indicator (Vertical.measurable_simplex _ _))

theorem factor {t : ℝ} (ht : t ∈ Ioo a b) :
    (fun y => slice w a b (t,y)) = fun y => ((t:ℂ) - w (Fin.last d))⁻¹ *
      (simplex d a t).indicator (segmentKernel 0 1 (w ∘ Fin.castSucc)) y := by
  funext y
  change (simplex (d+1) a b).indicator (segmentKernel 0 1 w) (Fin.snoc y t) = _
  by_cases hy : y ∈ simplex d a t
  · rw [indicator_of_mem (snoc_mem.mpr ⟨ht,hy⟩),indicator_of_mem hy,
      segmentKernel,Fin.prod_univ_castSucc,mul_comm]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,segmentKernel,sub_zero,zero_add,
      mul_one,one_div,Function.comp_apply]
  · rw [indicator_of_notMem (mt (fun h => (snoc_mem.mp h).2) hy),
      indicator_of_notMem hy,mul_zero]

theorem inner_eq :
    (fun t => ∫ y, slice w a b (t,y)) = (Ioo a b).indicator (outer w a) := by
  funext t
  by_cases ht : t ∈ Ioo a b
  · rw [indicator_of_mem ht, factor ht,integral_const_mul,
      integral_indicator (Vertical.measurable_simplex _ _)]
    rfl
  · have hz (y : Fin d → ℝ) : slice w a b (t,y) = 0 :=
      indicator_of_notMem (mt (fun h => (snoc_mem.mp h).1) ht) _
    simp [hz,ht]

theorem outer_integrable (hi : IntegrableOn (segmentKernel 0 1 w) (simplex (d+1) a b)) :
    IntegrableOn (outer w a) (Ioo a b) := by
  rw [← integrable_indicator_iff measurableSet_Ioo,← inner_eq]
  exact (split hi).1.integral_prod_left

theorem prefix_ae (hi : IntegrableOn (segmentKernel 0 1 w) (simplex (d+1) a b)) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioo a b),
      IntegrableOn (segmentKernel 0 1 (w ∘ Fin.castSucc)) (simplex d a t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (split hi).1.prod_right_ae,
    ae_restrict_of_ae (Measure.ae_ne volume (w (Fin.last d)).re)] with t ht hs hne'
  have hne : ((t:ℂ) - w (Fin.last d))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply sub_ne_zero.mpr
    exact fun h => hne' (congrArg Complex.re h)
  rw [← integrable_indicator_iff (Vertical.measurable_simplex _ _)]
  rw [factor ht] at hs
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne) _).mp hs

end SegmentSlices
open SegmentSlices

/-- Every strict truncation of the prefix is integrable. Choose a slice
strictly beyond the requested cutoff and restrict its simplex. -/
theorem prefix_integrable {w : Fin (d+1) → ℂ} {b x : ℝ} (hx : x ∈ Ioo 0 b)
    (hi : IntegrableOn (segmentKernel 0 1 w) (simplex (d+1) 0 b)) :
    IntegrableOn (segmentKernel 0 1 (w ∘ Fin.castSucc)) (simplex d 0 x) := by
  have hp : volume (Ioo x b) ≠ 0 :=
    (IsOpen.measure_pos volume isOpen_Ioo (Set.nonempty_Ioo.mpr hx.2)).ne'
  have hs : Ioo x b ⊆ Ioo 0 b := Set.Ioo_subset_Ioo hx.1.le le_rfl
  obtain ⟨t,ht,hit⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_restrict_of_ae_restrict_of_subset hs (prefix_ae hi))
  exact hit.mono_set (fun _ hy => ⟨fun i => ⟨(hy.1 i).1,(hy.1 i).2.trans ht.1⟩,hy.2⟩)

/-- Last-coordinate Fubini for arbitrary real bounds. -/
theorem segment_fubini {w : Fin (d+1) → ℂ} {a b : ℝ}
    (hi : IntegrableOn (segmentKernel 0 1 w) (simplex (d+1) a b)) :
    (∫ z in simplex (d+1) a b, segmentKernel 0 1 w z) =
      ∫ t : ℝ in Ioo a b, ((t:ℂ) - w (Fin.last d))⁻¹ *
        ∫ y in simplex d a t, segmentKernel 0 1 (w ∘ Fin.castSucc) y := by
  obtain ⟨hf,he⟩ := SegmentSlices.split hi
  rw [← he,integral_prod _ hf,inner_eq,integral_indicator measurableSet_Ioo]
  rfl

theorem segment_integral_eq_segmentRec {w : Fin d → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hi : IntegrableOn (segmentKernel 0 1 w) (simplex d 0 x)) :
    (∫ z in simplex d 0 x, segmentKernel 0 1 w z) = segmentRec w x := by
  induction d generalizing x with
  | zero =>
    have hs : simplex 0 0 x = univ := by
      exact Set.eq_univ_of_forall (fun _ => ⟨fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩)
    have hv : volume (univ : Set (Fin 0 → ℝ)) = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
    simp [hs,segmentKernel,measureReal_def,hv]
  | succ d ih =>
    rw [segment_fubini hi,segmentRec_succ,intervalIntegral.integral_of_le hx,
      integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,prefix_ae hi] with t ht hp
    rw [ih ht.1.le hp]

theorem segmentRec_integrable {w : Fin (d+1) → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hi : IntegrableOn (segmentKernel 0 1 w) (simplex (d+1) 0 x)) :
    IntervalIntegrable (fun t : ℝ => ((t:ℂ) - w (Fin.last d))⁻¹ *
      segmentRec (w ∘ Fin.castSucc) t) volume 0 x := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mpr
  apply Integrable.congr (outer_integrable hi)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,prefix_ae hi] with t ht hp
  unfold outer
  rw [segment_integral_eq_segmentRec ht.1.le hp]

theorem segmentValue_eq_segmentRec {w : Fin d → ℂ}
    (hi : IntegrableOn (segmentKernel 0 1 w) (simplex d 0 1)) :
    segmentValue 0 1 w = segmentRec w 1 :=
  segment_integral_eq_segmentRec zero_le_one hi

end PeriodFactor.Numbers
