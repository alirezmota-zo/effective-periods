module

public import PeriodFactor.ComplexSimplex

@[expose] public section


/-!
# Straight complex paths

Use the parametrization γ(t) = a + t(b-a) of an algebraic segment.
The differential γ'(t) dt is included in every letter. Normalizing the
letters by the same affine map reduces the integral to the real unit interval.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory

variable {d : ℕ}

def segmentKernel (a b : ℂ) (w : Fin d → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∏ i, (b - a) / (a + (x i : ℂ) * (b - a) - w i)

def segmentValue (a b : ℂ) (w : Fin d → ℂ) : ℂ :=
  ∫ x in simplex d 0 1, segmentKernel a b w x

theorem segment_mem {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (hab : a ≠ b) {w : Fin d → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i))
    (hn : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w i)
    (hi : IntegrableOn (segmentKernel a b w) (simplex d 0 1)) :
    segmentValue a b w ∈ P := by
  let u := fun i ↦ (w i - a) / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hu (i) : IsAlgebraic ℚ (u i) := by
    rw [show u i = (w i - a) * (b - a)⁻¹ from div_eq_mul_inv ..]
    exact ((hw i).sub ha).mul (hb.sub ha).inv
  have hn' : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, (t : ℂ) ≠ u i := by
    intro i t ht he
    apply hn i t ht
    rw [(eq_div_iff hba).mp he, add_sub_cancel]
  have f : segmentKernel a b w = fun x : Fin d → ℝ ↦ ∏ i, ((x i : ℂ) - u i)⁻¹ := by
    funext x
    unfold segmentKernel
    apply Finset.prod_congr rfl
    intro i _
    unfold u
    conv_rhs => rw [← mul_div_cancel_right₀ (x i : ℂ) hba, ← sub_div, inv_div]
    congr 1
    ring
  rw [segmentValue, f]
  rw [f] at hi
  exact complex_simplex_mem isAlgebraic_zero isAlgebraic_one hu hn' hi

/-- Away from both endpoints and the interior, convergence follows from a
continuous bound on the closed parameter cube. -/
theorem segment_integrable {a b : ℂ} {w : Fin d → ℂ}
    (hn : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w i) :
    IntegrableOn (segmentKernel a b w) (simplex d 0 1) := by
  let K := Set.univ.pi (fun _ : Fin d ↦ Icc (0:ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hc : ContinuousOn (segmentKernel a b w) K := by
    unfold segmentKernel
    apply continuousOn_finset_prod
    intro i _
    apply ContinuousOn.div
    · exact continuousOn_const
    · fun_prop
    · intro x hx
      exact sub_ne_zero.mpr (hn i _ (Set.mem_univ_pi.mp hx i))
  exact (hc.integrableOn_compact hK).mono_set
    (fun _ hx ↦ Set.mem_univ_pi.mpr fun i ↦ Ioo_subset_Icc_self (hx.1 i))

/-- Every word of arbitrary length in algebraic letters avoiding the whole
closed segment gives a convergent effective numerical period. -/
theorem regular_segment_mem {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (hab : a ≠ b) {w : Fin d → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i))
    (hn : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w i) :
    segmentValue a b w ∈ P :=
  segment_mem ha hb hab hw (fun i t ht ↦ hn i t (Ioo_subset_Icc_self ht)) (segment_integrable hn)

end PeriodFactor.Numbers
