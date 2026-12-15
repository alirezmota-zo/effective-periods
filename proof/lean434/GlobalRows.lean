import SpectralSpan
import RelationMap
import RowDerivative
import RawMatrix

/-! # Simultaneous finite rows on integral generators

For each generator the same finite row works for the whole family. The
bases diagonalizing the individual endomorphisms may vary. Recovering
their graded paths yields a common finite-dimensional space for the
tangents at that generator.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Moving Matrix
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

def RowAction {I ι : Type} [Fintype ι] [DecidableEq ι] (F : I → P →ₐ[k] P)
    (r : ι → P) (q v : I → Matrix ι ι k) (w : ι → ℕ) : Prop :=
  ∀ i j, F i (r j) = ∑ l, (q i * diagonal (fun a => (2 : k)^w a) * v i) l j • r l

def IntegralRows {I : Type} (F : I → P →ₐ[k] P) : Prop :=
  ∀ a ∈ integralInputs, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (r : ι → P) (q v : I → Matrix ι ι k) (w : ι → ℕ) (j : ι),
    a = r j ∧ (∀ i, q i * v i = 1) ∧ (∀ i, v i * q i = 1) ∧ RowAction F r q v w

variable {I : Type} {F : I → P →ₐ[k] P}

theorem IntegralRows.entry (R : IntegralRows F) (i : I) {a : P} (ha : a ∈ integralInputs) :
    Grading.RowEntry (F i) a := by
  obtain ⟨ι, fi, di, r, q, v, w, j, rfl, hq, hv, hr⟩ := R a ha
  refine ⟨ι, fi, di, r, q i * diagonal (fun b => (2 : k)^w b) * v i, q i, v i, w, j,
    rfl, ?_, hq i, ?_⟩
  · funext b
    simp only [Function.comp_apply, hr i b, Matrix.vecMul, dotProduct, Matrix.map_apply,
      Algebra.smul_def, mul_comm]
  · rw [Matrix.mul_assoc _ (v i) (q i), hv, Matrix.mul_one]

theorem IntegralRows.lift (R : IntegralRows F) :
    ∃ T : I → Grading k P, (∀ i a, ((T i).H a).eval 2 = F i a) ∧
      ∀ a ∈ integralInputs, ∃ V : Submodule k P, FiniteDimensional k V ∧
        ∀ i, Grading.tangent (T i).H a ∈ V := by
  have h (i : I) : ∃ G : Grading k P, ∀ a, (G.H a).eval 2 = F i a := by
    apply Grading.of_doubling
    apply Grading.exists_poly_of_integral_rows
    exact fun _ ha => Submodule.subset_span (R.entry i ha)
  choose T ht using h
  refine ⟨T, ht, ?_⟩
  intro a ha
  obtain ⟨ι, fi, di, r, q, v, w, j, rfl, hq, hv, hr⟩ := R a ha
  refine ⟨Submodule.span k (Set.range r), FiniteDimensional.span_of_finite k
    (Set.finite_range r), ?_⟩
  intro i
  rw [(T i).row_tangent (ht i) r (q i) (v i) w (hq i) (hv i) (hr i)]
  refine Submodule.sum_mem _ fun l _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))

end PeriodFactor.Numbers
