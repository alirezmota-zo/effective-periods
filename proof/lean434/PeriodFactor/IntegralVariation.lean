import PeriodFactor.Derivation
import PeriodFactor.Application
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# A first-order test on numerical integral relations

The symbol algebra has variables for formal translation parameters, for
the Tate period and the proposed coordinates, and for every value in the
rational integral presentation. A candidate first variation specifies only
the images of the integral symbols. Its evaluation must be triangular and
it must respect vanishing polynomial relations to first order.

The implications proved here require no injectivity of evaluation. They
do not construct a first variation for any particular nonempty family of
numerical periods.
-/

namespace PeriodFactor.Numbers
open MvPolynomial LocalExp
noncomputable section
variable {σ : Type}

/-- A label for each actual rational integral value. -/
abbrev IntegralLabel := {a : P // (a : ℂ) ∈ generators}

namespace IntegralVariation

/-- Parameter labels, the Tate and coordinate labels, and integral labels. -/
abbrev Label (σ : Type) := σ ⊕ (Option σ ⊕ IntegralLabel)
abbrev Symbols (σ : Type) := MvPolynomial (Label σ) k

def values (y : σ → P) : Label σ → MvPolynomial σ P :=
  Sum.elim X (Sum.elim (fun j => C (j.elim tau y)) (fun g => C g.val))

def realize (y : σ → P) : Symbols σ →ₐ[k] MvPolynomial σ P := aeval (values y)

/-- Only the variation of the integrals has to be supplied. -/
def tangent (v : IntegralLabel → Symbols σ) : Label σ → Symbols σ :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun j => j.elim 0 (fun i => X (Sum.inl i))) v)

def differentiate (v : IntegralLabel → Symbols σ) :
    Derivation k (Symbols σ) (Symbols σ) := mkDerivation k (tangent v)

def degree (r : IntegralLabel → ℕ) : Label σ → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun g => r g + 2))

theorem values_span (y : σ → P) : Algebra.adjoin k (Set.range (values y)) = ⊤ := by
  let S := Algebra.adjoin k (Set.range (values y))
  have gen (i : Label σ) : values y i ∈ S := Algebra.subset_adjoin ⟨i,rfl⟩
  have constants (x : ℂ) (hx : x ∈ P) : C (⟨x,hx⟩ : P) ∈ S := by
    change x ∈ Algebra.adjoin k generators at hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact gen (.inr (.inr ⟨⟨x,Algebra.subset_adjoin h⟩,h⟩))
    | algebraMap c => exact S.algebraMap_mem c
    | add a b ha hb ih jh =>
      change C ((⟨a,ha⟩ : P) + (⟨b,hb⟩ : P)) ∈ S
      rw [map_add]
      exact S.add_mem ih jh
    | mul a b ha hb ih jh =>
      change C ((⟨a,ha⟩ : P) * (⟨b,hb⟩ : P)) ∈ S
      rw [map_mul]
      exact S.mul_mem ih jh
  apply top_unique
  intro a ha
  clear ha
  induction a using MvPolynomial.induction_on with
  | C x => exact constants x.val x.property
  | add _ _ hu hv => exact S.add_mem hu hv
  | mul_X _ i hu => exact S.mul_mem hu (gen (.inl i))

theorem realize_onto (y : σ → P) : Function.Surjective (realize y) := by
  rw [← AlgHom.range_eq_top,realize,← Algebra.adjoin_range_eq_range_aeval]
  exact values_span y

end IntegralVariation

open IntegralVariation

/-- First-order arithmetic premises on rational integrals. No infinitesimal
or finite transformations of the numerical period algebra are assumed. -/
structure IntegralVariation (y : σ → P) where
  rank : IntegralLabel → ℕ
  variation : IntegralLabel → Symbols σ
  lower : ∀ g, realize y (variation g) ∈ Algebra.adjoin k
    (values y '' {j | degree rank j < rank g + 2})
  relations : ∀ F, realize y F = 0 → realize y (differentiate variation F) = 0

namespace IntegralVariation

variable {y : σ → P} (V : IntegralVariation y)

/-- The numerical derivation obtained by descent. -/
def numerical : Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
  Derivation.liftOfSurjective (realize_onto y) V.relations

theorem numerical_values (i : Label σ) :
    V.numerical (values y i) = realize y (tangent V.variation i) := by
  have h := Derivation.liftOfSurjective_apply (realize_onto y) V.relations (X i)
  change V.numerical (realize y (X i)) =
    realize y (mkDerivation k (tangent V.variation) (X i)) at h
  rw [mkDerivation_X] at h
  have hi : realize y (X i) = values y i := aeval_X _ _
  rw [hi] at h
  exact h

def D : Module.End ℚ (MvPolynomial σ P) :=
  V.numerical.toLinearMap.restrictScalars ℚ

theorem leibniz : Leibniz (A := MvPolynomial σ P) V.D := by
  intro a b
  change V.numerical (a*b) = a * V.numerical b + V.numerical a * b
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]

theorem killsX (i : σ) : V.D (X i) = 0 :=
  (V.numerical_values (.inl i)).trans (map_zero _)

theorem tate : V.D (C tau) = 0 :=
  (V.numerical_values (.inr (.inl none))).trans (map_zero _)

set_option maxHeartbeats 1000000 in
theorem slice (i : σ) : V.D (C (y i)) = X i :=
  (V.numerical_values (.inr (.inl (some i)))).trans
    (show realize y (X (.inl i)) = values y (.inl i) from aeval_X (values y) (.inl i))

theorem terminates (a : MvPolynomial σ P) : Dies V.D a := by
  refine V.leibniz.triangular (values y) (degree V.rank) (values_span y) ?_ a
  rintro (i | ((_ | i) | g))
  · change V.D (X i) ∈ _
    rw [V.killsX]
    exact Subalgebra.zero_mem _
  · change V.D (C tau) ∈ _
    rw [V.tate]
    exact Subalgebra.zero_mem _
  · change V.D (C (y i)) ∈ _
    rw [V.slice]
    exact Algebra.subset_adjoin ⟨.inl i, Nat.zero_lt_one,rfl⟩
  · change V.numerical (values y (.inr (.inr g))) ∈ _
    rw [V.numerical_values]
    exact V.lower g

def pencil : Pencil y tau :=
  ⟨V.D,V.leibniz,V.terminates,V.killsX,V.slice,V.tate⟩

/-- The image condition concerns only the chosen family of numbers. Every
component involving a finite substitution comes from the first-order test. -/
def coordinates {B : Subalgebra k ℂ}
    (image_eq : (P.val.comp (present k tau y)).range = B) : Coordinates B σ where
  y := y
  T := V.pencil.transport
  fixed := fun c => V.pencil.fixed c
  fixed_tau := V.pencil.fixed_tau
  image_eq := image_eq

end IntegralVariation

end
end PeriodFactor.Numbers
