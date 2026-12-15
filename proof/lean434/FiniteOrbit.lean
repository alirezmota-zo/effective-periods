import GlobalRows
import DyadicWeights
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Finite orbits and invertibility of doubling operators

A common finite row for each integral gives a stable subspace for
all words in the operators. Products of two such spaces are again
finite-dimensional. Evaluating each recovered grading at one half
inverts the corresponding doubling.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Moving Polynomial
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000

variable {I : Type} {F : I → P →ₐ[k] P}

def act2Hom (F : I → P →ₐ[k] P) : List I → P →ₐ[k] P
  | [] => AlgHom.id k P
  | i :: l => (F i).comp (act2Hom F l)

theorem act2Hom_apply (F : I → P →ₐ[k] P) (l : List I) (a : P) :
    act2Hom F l a = act2 F l a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change F i (act2Hom F l a) = F i (act2 F l a)
    rw [ih]

/-- Within a fixed row, every word preserves the row span. -/
theorem RowAction.word {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ι → P} {q v : I → Matrix ι ι k} {w : ι → ℕ}
    (h : RowAction F r q v w) (l : List I) (j : ι) :
    act2 F l (r j) ∈ Submodule.span k (Set.range r) := by
  let V := Submodule.span k (Set.range r)
  have stable (i : I) : V ≤ V.comap (F i).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change F i (r b) ∈ V
    rw [h]
    exact V.sum_mem fun t _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self t))
  induction l with
  | nil => exact Submodule.subset_span (Set.mem_range_self j)
  | cons i l ih => exact stable i ih

private def boundedOrbit (F : I → P →ₐ[k] P) (a : P) : Prop :=
  ∃ V : Submodule k P, FiniteDimensional k V ∧ ∀ l, act2Hom F l a ∈ V

private theorem IntegralRows.bounded (R : IntegralRows F) (a : P) : boundedOrbit F a := by
  have ha : a ∈ Algebra.adjoin k integralInputs := by rw [integral_adjoin]; exact Algebra.mem_top
  apply Algebra.adjoin_induction (p := fun x _ => boundedOrbit F x) _ _ _ _ ha
  · intro b hb
    obtain ⟨ι, fi, di, r, q, v, w, j, rfl, _, _, hr⟩ := R b hb
    refine ⟨Submodule.span k (Set.range r), FiniteDimensional.span_of_finite k
      (Set.finite_range r), fun l => ?_⟩
    rw [act2Hom_apply]
    exact hr.word l j
  · intro c
    refine ⟨Submodule.span k {algebraMap k P c}, inferInstance, fun l => ?_⟩
    rw [AlgHom.commutes]
    exact Submodule.mem_span_singleton_self _
  · intro b c _ _ hb hc
    obtain ⟨V,hV,hu⟩ := hb
    obtain ⟨W,hW,hv⟩ := hc
    refine ⟨V ⊔ W,inferInstance, fun l => ?_⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hu l) (hv l)
  · intro b c _ _ hb hc
    obtain ⟨V,hV,hu⟩ := hb
    obtain ⟨W,hW,hv⟩ := hc
    refine ⟨V * W,Module.Finite.iff_fg.mpr (Submodule.FG.of_finite.mul
      Submodule.FG.of_finite), fun l => ?_⟩
    rw [map_mul]
    exact Submodule.mul_mem_mul (hu l) (hv l)

theorem IntegralRows.orbit_finite (R : IntegralRows F) (a : P) :
    FiniteDimensional k (Submodule.span k (Set.range fun l => act2 F l a)) := by
  obtain ⟨V,hV,h⟩ := R.bounded a
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  change act2 F l a ∈ V
  rw [← act2Hom_apply]
  exact h l

private def atParam (G : Grading k P) (t : k) : P →ₐ[k] P :=
  ((aeval (algebraMap k P t) : Polynomial P →ₐ[P] P).restrictScalars k).comp G.H

private theorem atParam_apply (G : Grading k P) (t : k) (a : P) :
    atParam G t a = (G.H a).eval (algebraMap k P t) := by
  change aeval (algebraMap k P t) (G.H a) = _
  rw [coe_aeval_eq_eval]

private theorem atParam_inverse (G : Grading k P) {s t : k} (h : s*t = 1) (a : P) :
    atParam G s (atParam G t a) = a := by
  rw [atParam_apply G t, eval_eq_sum, Polynomial.sum, map_sum]
  refine (Finset.sum_congr rfl ?_).trans (G.decompose a)
  intro j _
  rw [map_mul, map_pow, AlgHom.commutes, atParam_apply, G.graded, eval_monomial,
    mul_assoc, ← mul_pow, ← map_mul, h, map_one, one_pow, mul_one]

theorem IntegralRows.bijective (R : IntegralRows F) (i : I) : Function.Bijective (F i) := by
  obtain ⟨T,ht,_⟩ := R.lift
  have e : F i = atParam (T i) 2 := by
    apply AlgHom.ext
    intro a
    rw [atParam_apply, map_ofNat, ht]
  rw [e]
  have ne : (2 : k) ≠ 0 := by norm_num
  exact ⟨Function.LeftInverse.injective (atParam_inverse (T i) (inv_mul_cancel₀ ne)),
    Function.RightInverse.surjective (atParam_inverse (T i) (mul_inv_cancel₀ ne))⟩

theorem IntegralRows.injective (R : IntegralRows F) (i : I) : Function.Injective (F i) :=
  (R.bijective i).1

theorem IntegralRows.surjective (R : IntegralRows F) (i : I) : Function.Surjective (F i) :=
  (R.bijective i).2

end PeriodFactor.Numbers

#check PeriodFactor.Numbers.IntegralRows.orbit_finite
#check PeriodFactor.Numbers.IntegralRows.bijective
#print axioms PeriodFactor.Numbers.IntegralRows.orbit_finite
#print axioms PeriodFactor.Numbers.IntegralRows.bijective
