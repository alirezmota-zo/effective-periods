module

public import PeriodFactor.ProductSpace
public import PeriodFactor.Translation
public import PeriodFactor.Vertical
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


/-!
# Arbitrary algebraic punctures in convergent straight-segment integrals

After a real translation, every pole is purely imaginary. An auxiliary integral
moves a nonreal pole from a rational height to its given algebraic height.
This realizes the value, up to an algebraic scalar, as the integral of a
Gaussian rational function. A compact bound controls absolute convergence
even when some of the original letters lie at the endpoints.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial
variable {d : ℕ}

namespace Vertical

abbrev V (d : ℕ) := Fin d → ℝ
abbrev W (d : ℕ) := V d × V d

def rect (c : V d) := Set.univ.pi (fun i ↦ Ioc (lower (c i) : ℝ) (upper (c i)))
def cover (c : V d) := Set.univ.pi (fun i ↦ Icc (lower (c i) : ℝ) (upper (c i)))

def F (c : V d) (z : W d) : ℂ := ∏ i, top (c i) (z.1 i)
def G (c : V d) (z : W d) : ℂ := ∏ i, bot (c i) (z.1 i) (z.2 i)

def basic (c : V d) (x : V d) : ℂ := ∏ i, ((x i : ℂ) - (c i : ℂ)*Complex.I)⁻¹

def correction (c x t : ℝ) : ℂ := if c = 0 then 1 else
  ((x : ℂ) - (c : ℂ)*Complex.I) * (top c x / bot c x t)

def adjust (c : V d) (z : W d) : ℂ := ∏ i, correction (c i) (z.1 i) (z.2 i)

theorem measurable_simplex (a b : ℝ) : MeasurableSet (simplex d a b) := by
  have h₁ : MeasurableSet {x : V d | ∀ i, x i ∈ Ioo a b} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i)
  have h₂ : MeasurableSet {x : V d | ∀ i j, i < j → x i < x j} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  exact h₁.inter h₂

theorem algebraic_upper {c : ℝ} (hc : IsAlgebraic ℚ c) : IsAlgebraic ℚ (upper c) := by
  unfold upper
  split
  · exact isAlgebraic_nat 2
  · exact hc

theorem semi_rect {c : V d} (hc : ∀ i, IsAlgebraic ℚ (c i)) : Semi d (rect c) := by
  have h (i : Fin d) := (algebraicIoc (isAlgebraic_rat ℚ (A := ℝ) (lower (c i)))
    (algebraic_upper (hc i))).pullback (fun _ ↦ X (R := ℚ) i)
  have g : Semi d {x | ∀ i, x i ∈ Ioc (lower (c i) : ℝ) (upper (c i))} := by
    apply Semi.all
    intro i
    have hi := h i
    simp only [aeval_X] at hi
    exact hi
  simpa only [rect, Set.pi, Set.mem_univ, forall_const] using g

theorem box_subset (c : V d) : rect c ⊆ cover c :=
  fun _ ht ↦ Set.mem_univ_pi.mpr fun i ↦ Ioc_subset_Icc_self (Set.mem_univ_pi.mp ht i)

theorem box_compact (c : V d) : IsCompact (cover c) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem factor (c : V d) (z : W d) : F c z / G c z = basic c z.1 * adjust c z := by
  rw [F,G,basic,adjust,← Finset.prod_div_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : c i = 0
  · simp [correction,hi,top,bot]
  · have hne := vertical_nz hi (right_mem_Icc.mpr (span_pos (c i)).le) (z.1 i)
    rw [upper, if_neg hi] at hne
    rw [correction, if_neg hi, inv_mul_cancel_left₀ hne]

theorem cont_adjust (c : V d) (K : Set (V d)) :
    ContinuousOn (adjust c) (K ×ˢ cover c) := by
  unfold adjust
  apply continuousOn_finset_prod
  intro i _
  by_cases hi : c i = 0
  · simp only [correction, if_pos hi]
    exact continuousOn_const
  · simp only [correction, hi, if_false, top, bot]
    apply ContinuousOn.mul
    · fun_prop
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      exact pow_ne_zero _ (vertical_nz hi (Set.mem_univ_pi.mp hz.2 i) _)

theorem lifted_integrable {c : V d} {s K : Set (V d)}
    (hs : MeasurableSet s) (hK : IsCompact K) (hsub : s ⊆ K)
    (hi : IntegrableOn (basic c) s) :
    IntegrableOn (fun z ↦ F c z / G c z) (s ×ˢ rect c) := by
  have ht : MeasurableSet (rect c) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  haveI : IsFiniteMeasure (volume.restrict (rect c)) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono (box_subset c))
      (box_compact c).measure_lt_top).ne
  have hy : IntegrableOn (fun z : W d ↦ basic c z.1) (s ×ˢ rect c) := by
    change Integrable _ ((volume.prod volume).restrict _)
    rw [← Measure.prod_restrict]
    exact Integrable.comp_fst hi _
  simp only [factor]
  exact hy.mul_continuousOn_of_subset (cont_adjust c K) (hs.prod ht)
    (hK.prod (box_compact c)) (Set.prod_mono hsub (box_subset c))

theorem rational_top (c : V d) : GaussianPoly (fun x : Fin (d+d) → ℝ ↦
      F c (fun i ↦ x (Fin.castAdd d i), fun i ↦ x (Fin.natAdd d i))) := by
  unfold F
  apply GaussianPoly.prod
  intro i
  by_cases hi : c i = 0
  · exact ⟨1,0,by simp [top,hi]⟩
  · exact ⟨X (Fin.castAdd d i), -C (lower (c i)), by simp [top,hi]⟩

theorem rational_bot (c : V d) : GaussianPoly (fun x : Fin (d+d) → ℝ ↦
      G c (fun i ↦ x (Fin.castAdd d i), fun i ↦ x (Fin.natAdd d i))) := by
  unfold G
  apply GaussianPoly.prod
  intro i
  by_cases hi : c i = 0
  · exact ⟨X (Fin.castAdd d i), 0, by simp [bot,hi]⟩
  · have h : GaussianPoly (fun x : Fin (d+d) → ℝ ↦
        (x (Fin.castAdd d i) : ℂ) - (x (Fin.natAdd d i) : ℂ)*Complex.I) :=
      ⟨X (Fin.castAdd d i), -X (Fin.natAdd d i), by simp⟩
    simpa only [bot, if_neg hi, sq] using h.mul h

def width (c : V d) : ℂ := ∏ i, ((upper (c i) : ℂ) - (lower (c i) : ℂ))

theorem width_ne_zero (c : V d) : width c ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (span_pos _)).ne'

theorem width_inv_mem {c : V d} (hc : ∀ i, IsAlgebraic ℚ (c i)) :
    (width c)⁻¹ ∈ P := by
  rw [width, ← Finset.prod_inv_distrib]
  apply P.prod_mem
  intro i _
  apply algebraic_mem
  apply IsAlgebraic.inv
  rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub]
  exact (isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) (A := ℂ)
    (algebraMap ℝ ℂ).injective).mpr ((algebraic_upper (hc i)).sub (isAlgebraic_rat ℚ _))

theorem inner (c x : V d) :
    (∫ y in rect c, F c (x,y) / G c (x,y)) = width c * basic c x := by
  have hr : (volume : Measure (V d)).restrict (rect c) =
      Measure.pi (fun i ↦ volume.restrict (Ioc (lower (c i) : ℝ) (upper (c i)))) :=
    Measure.restrict_pi_pi (fun _ : Fin d ↦ volume)
      (fun i ↦ Ioc (lower (c i) : ℝ) (upper (c i)))
  simp only [hr, F,G,← Finset.prod_div_distrib]
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ ℝ)
      (fun i y ↦ top (c i) (x i) / bot (c i) (x i) y)]
  simp only [vertical, Finset.prod_mul_distrib, width, basic]

theorem basic_mem {c : V d} (hc : ∀ i, IsAlgebraic ℚ (c i))
    {s K : Set (V d)} (hs : MeasurableSet s) (hs' : Semi d s)
    (hK : IsCompact K) (hsub : s ⊆ K)
    (hn : ∀ x ∈ s, ∀ i, c i = 0 → x i ≠ 0) (hi : IntegrableOn (basic c) s) :
    (∫ x in s, basic c x) ∈ P := by
  have hG : ∀ z ∈ s ×ˢ rect c, G c z ≠ 0 := by
    intro z hz
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases h : c i = 0
    · rw [bot, if_pos h]
      exact Complex.ofReal_ne_zero.mpr (hn _ hz.1 i h)
    · rw [bot, if_neg h]
      exact pow_ne_zero _ (vertical_nz h (Set.mem_univ_pi.mp (box_subset c hz.2) i) _)
  have hint := lifted_integrable hs hK hsub hi
  have H := prod_integral_mem hs' (semi_rect hc) (F := F c) (G := G c)
    (rational_top c) (rational_bot c) hG hint
  have He : (∫ z in s ×ˢ rect c, F c z / G c z) =
      width c * ∫ x in s, basic c x := by
    have hprod := setIntegral_prod (μ := volume) (ν := volume)
      (fun z ↦ F c z / G c z) hint
    change (∫ z in s ×ˢ rect c, F c z / G c z) = _ at hprod
    rw [hprod]
    simp_rw [inner]
    rw [integral_const_mul]
  rw [He] at H
  simpa only [inv_mul_cancel_left₀ (width_ne_zero c)] using P.mul_mem (width_inv_mem hc) H

end Vertical

/-- Arbitrary algebraic letters, including nonreal ones. Endpoint poles
are allowed subject to absolute integrability of the whole simplex kernel. -/
theorem complex_simplex_mem {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    {w : Fin d → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i))
    (hn : ∀ i, ∀ t ∈ Ioo a b, (t : ℂ) ≠ w i)
    (hi : IntegrableOn (fun x : Fin d → ℝ ↦ ∏ i, ((x i : ℂ) - w i)⁻¹) (simplex d a b)) :
    (∫ x in simplex d a b, ∏ i, ((x i : ℂ) - w i)⁻¹) ∈ P := by
  let r := fun i ↦ (w i).re
  let c := fun i ↦ (w i).im
  let s := ((· + r) ⁻¹' simplex d a b)
  let K := Set.univ.pi (fun i ↦ Icc (a - r i) (b - r i))
  have hr (i) : IsAlgebraic ℚ (r i) := (algebraic_parts (hw i)).1
  have hc (i) : IsAlgebraic ℚ (c i) := (algebraic_parts (hw i)).2.1
  have hs : MeasurableSet s :=
    (Vertical.measurable_simplex a b).preimage (measurable_add_const r)
  have hk : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : s ⊆ K := by
    intro x hx
    apply Set.mem_univ_pi.mpr
    intro i
    have H : x i + r i ∈ Ioo a b := hx.1 i
    exact ⟨sub_le_iff_le_add.mpr H.1.le, le_sub_iff_add_le.mpr H.2.le⟩
  have hne : ∀ x ∈ s, ∀ i, c i = 0 → x i ≠ 0 := by
    intro x hx i hc' hzero
    apply hn i (x i + r i) (hx.1 i)
    rw [hzero, zero_add]
    exact Complex.ext (by rfl) (by rw [Complex.ofReal_im]; exact hc'.symm)
  let f := fun x : Fin d → ℝ ↦ ∏ i, ((x i : ℂ) - w i)⁻¹
  have htrans : (fun x ↦ f (x + r)) = Vertical.basic c := by
    funext x
    unfold f Vertical.basic
    apply Finset.prod_congr rfl
    intro i _
    rw [Pi.add_apply, Complex.ofReal_add]
    have he : (r i : ℂ) + (c i : ℂ) * Complex.I = w i := Complex.re_add_im _
    congr 1
    linear_combination he
  have hp := measurePreserving_add_right volume r
  have hin : IntegrableOn (Vertical.basic c) s := by
    rw [← htrans]
    exact (hp.integrableOn_comp_preimage (measurableEmbedding_addRight r)).mpr hi
  rw [← hp.setIntegral_preimage_emb (measurableEmbedding_addRight r) f (simplex d a b),
    htrans]
  exact Vertical.basic_mem hc hs (semi_shift ha hb hr) hk hsub hne hin

end PeriodFactor.Numbers
