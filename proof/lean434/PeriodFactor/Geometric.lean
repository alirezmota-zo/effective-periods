import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products of independent series over a finite set of indices

Fubini with counting measure gives absolute summability and computes the sum.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory

theorem multi_sum {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable (f i)) :
    Summable (fun a : ι → ℕ ↦ ∏ j, f j (a j)) ∧
    (∑' a : ι → ℕ, ∏ j, f j (a j)) = ∏ j, ∑' n, f j n := by
  have hi : ∀ i, Integrable (f i) Measure.count := fun i ↦
    integrable_count_iff.mpr (hf i).norm
  have h := Integrable.fintype_prod (μ := fun _ ↦ Measure.count) hi
  have hcount : Measure.pi (fun _ : ι ↦ (Measure.count : Measure ℕ)) =
      (Measure.count : Measure (ι → ℕ)) := by
    apply Measure.ext_of_singleton
    intro a
    simp
  constructor
  · rw [hcount] at h
    exact (integrable_count_iff.mp h).of_norm
  · have H := integral_fintype_prod_eq_prod (E := fun _ : ι ↦ ℕ)
      (μ := fun _ ↦ Measure.count) f
    rw [integral_countable' h] at H
    simp_rw [fun i ↦ integral_countable' (hi i)] at H
    simpa [measureReal_def] using H

theorem multi_geom {d : ℕ} {z : Fin d → ℝ} (h : ∀ j, z j ∈ Set.Ioo 0 1) :
    (∑' a : Fin d → ℕ, ∏ j, (z j) ^ (a j)) = ∏ j, (1 - z j)⁻¹ := by
  have hsum := multi_sum (fun j ↦ fun n ↦ (z j) ^ n)
    (fun j ↦ summable_geometric_of_lt_one (h j).1.le (h j).2)
  rw [hsum.2]
  exact Finset.prod_congr rfl fun j _ ↦ tsum_geometric_of_lt_one (h j).1.le (h j).2

end PeriodFactor.Numbers
