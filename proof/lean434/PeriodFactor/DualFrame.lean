import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Set.Finite.Lattice

/-!
# Extracting coordinate responses from separating tangents

Testing a different tangent for each nonzero finite combination suffices.
Extending the inverse of the synthesis map on its range gives a single
linear map on the dual, with finite support at every input. An independent
weight bound lets us assemble supports even for infinite weight classes.
-/

namespace PeriodFactor.Moving

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem independent_of_eval (f : ι → (V →ₗ[k] k))
    (h : ∀ c : ι →₀ k, c ≠ 0 → ∃ v : V, ∑ j ∈ c.support, c j * f j v ≠ 0) :
    LinearIndependent k f := by
  refine linearIndependent_iff.mpr fun c hc => ?_
  by_contra hn
  obtain ⟨v,hv⟩ := h c hn
  apply hv
  have eq := LinearMap.congr_fun hc v
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] using eq

theorem dual_frame (f : ι → (V →ₗ[k] k)) (h : LinearIndependent k f) :
    ∃ q : (V →ₗ[k] k) →ₗ[k] (ι →₀ k), ∀ j, q (f j) = Finsupp.single j 1 := by
  obtain ⟨q,hq⟩ := (Finsupp.linearCombination k f).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp h)
  refine ⟨q,fun j => ?_⟩
  simpa only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,
    LinearMap.id_apply] using LinearMap.congr_fun hq (Finsupp.single j 1)

theorem finite_support {A σ : Type*} [Zero A] (f : σ → A → A) (w : σ → ℕ)
    (rank : A → ℕ) (bound : ∀ i a, f i a ≠ 0 → w i ≤ rank a)
    (hf : ∀ s a, {i : {i // w i = s} | f i a ≠ 0}.Finite) :
    ∃ support : A → Finset σ, ∀ i a, i ∈ support a ↔ f i a ≠ 0 := by
  classical
  let fibers (s : ℕ) (a : A) : Set σ :=
    Subtype.val '' {i : {i // w i = s} | f i a ≠ 0}
  have finite (a : A) : {i | f i a ≠ 0}.Finite := by
    have hu : (⋃ s ∈ (↑(Finset.range (rank a + 1)) : Set ℕ), fibers s a).Finite :=
      (Finset.finite_toSet _).biUnion fun s _ => (hf s a).image Subtype.val
    apply hu.subset
    intro i hi
    refine Set.mem_iUnion₂.mpr ⟨w i,?_,⟨i,rfl⟩,hi,rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bound i a hi))
  exact ⟨fun a => (finite a).toFinset, fun _ _ => Set.Finite.mem_toFinset _⟩

end PeriodFactor.Moving
