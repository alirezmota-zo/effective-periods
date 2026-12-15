import PeriodFactor.BlockOrbit
import PeriodFactor.EigenColumn
import PeriodFactor.FiniteHodge
import PeriodFactor.NumericalTower
import PeriodFactor.PolynomialMatrix

/-!
# Numerical criterion in terms of finite comparison blocks

All the hypotheses are explicit. A block is required for each pair of
expressions. A CM column is tested on an algebraic vector, not a divisor.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Galois HodgeWords NumberField Matrix

variable {J I : Type} [Nonempty J] {A : J → Subalgebra k ℂ}

structure FiniteComparison (F : FiniteHodge A I) where
  dir : Γ → I
  label : I → Γ
  section_dir : ∀ γ, label (dir γ) = γ
  generators : ∀ j, Set (A j)
  span : ∀ j, Algebra.adjoin k (generators j) = ⊤
  local_tests : ∀ j, ∀ a ∈ generators j, ∃ s : Finset k, ∀ γ δ : Γ,
    (∀ z ∈ s, γ z = δ z) → (F.f j (dir γ) a).eval 2 = (F.f j (dir δ) a).eval 2
  blocks : Blocks F.H dir label
  columns : ∀ E : IntermediateField ℚ k, ∀ [NumberField E] [IsCMField E] [IsGalois ℚ E],
    ∀ m : GalE E → ℕ, CM.Weight (flip E) 1 m →
      ∃ (D : ComparisonBlock F.H dir label) (v : D.ix → k), v ≠ 0 ∧
        ∀ (i : I) (u : kˣ), D.ρ (D.val (i,u)) *ᵥ v =
          ((u:k)^m ((restriction E (label i))⁻¹)) • v

variable {F : FiniteHodge A I}

theorem FiniteComparison.inverse_types (C : FiniteComparison F) : InverseTypes F.H C.label := by
  intro E _ _ _ m hm
  obtain ⟨D,v,hv,he⟩ := C.columns E m hm
  exact D.eigen_column hv he

def FiniteComparison.data (C : FiniteComparison F) : HodgeData I where
  H := F.H
  one := F.H_one
  tate := F.H_tate
  dir := C.dir
  label := C.label
  section_dir := C.section_dir
  same := C.blocks.same
  local_labels := F.local_labels_of_generators C.dir C.generators C.span C.local_tests
  paired := C.blocks.paired
  orbit := C.blocks.linear
  types := C.inverse_types.types

theorem target_of_finite_comparison (C : FiniteComparison F) (Q : MixedCoordinates) : Target :=
  target_of_hodge C.data Q

theorem target_of_finite_points {σ ρ : Type} (C : FiniteComparison F)
    (S : PointFamily zetaLog σ) (T : PointFamily iterated ρ) (n : Named S.y) : Target :=
  target_of_point_families C.data S T n

end PeriodFactor.Numbers
