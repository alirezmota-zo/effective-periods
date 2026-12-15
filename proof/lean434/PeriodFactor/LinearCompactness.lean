import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Compactness for arbitrary systems of linear equations

Every linear relation among the rows has finite support. A solution on
that support makes the same relation hold among the prescribed values.
The resulting linear map on the span of the rows extends to the ambient
space. No topology, cardinality bound or coherent family of finite
solutions is required.
-/

namespace PeriodFactor
open Finsupp
variable {k X Y M N : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N]

/-- Values prescribed on an arbitrary family in a vector space admit a
linear interpolant if they admit one on each finite subfamily. -/
theorem linear_interpolation (v : X → M) (rhs : X → N)
    (h : ∀ s : Finset X, ∃ f : M →ₗ[k] N, ∀ i ∈ s, f (v i) = rhs i) :
    ∃ f : M →ₗ[k] N, ∀ i, f (v i) = rhs i := by
  let A := linearCombination k v
  let B := linearCombination k rhs
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc
    obtain ⟨f,hf⟩ := h c.support
    have he : B c = f (A c) := by
      change linearCombination k rhs c = f (linearCombination k v c)
      rw [apply_linearCombination, linearCombination_apply, linearCombination_apply,
        Finsupp.sum, Finsupp.sum]
      exact Finset.sum_congr rfl (fun i hi => by rw [Function.comp_apply, hf i hi])
    change A c = 0 at hc
    change B c = 0
    rw [he,hc,map_zero]
  let L := ((LinearMap.ker A).liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := L.exists_extend
  have hfact (c : X →₀ k) : g (A c) = B c := by
    have eq := LinearMap.congr_fun hg ⟨A c, c, rfl⟩
    change g (A c) = (LinearMap.ker A).liftQ B hker
      (A.quotKerEquivRange.symm ⟨A c, c, rfl⟩) at eq
    erw [LinearMap.quotKerEquivRange_symm_apply_image] at eq
    exact eq
  refine ⟨g,fun i => ?_⟩
  simpa only [A,B,linearCombination_single,one_smul] using hfact (single i 1)

/-- Each row has finite support, with no uniform bound. The unknowns may
take values in any vector space, even one of infinite dimension. -/
theorem linear_compactness_vector (coeff : X → Y →₀ k) (rhs : X → N)
    (h : ∀ s : Finset X, ∃ f : Y → N,
      ∀ i ∈ s, linearCombination k f (coeff i) = rhs i) :
    ∃ f : Y → N, ∀ i, linearCombination k f (coeff i) = rhs i := by
  have hf (s : Finset X) : ∃ f : (Y →₀ k) →ₗ[k] N, ∀ i ∈ s, f (coeff i) = rhs i := by
    obtain ⟨v,hv⟩ := h s
    exact ⟨linearCombination k v,hv⟩
  obtain ⟨g,hg⟩ := linear_interpolation coeff rhs hf
  let f := fun y => g (single y 1)
  have he : linearCombination k f = g := by
    ext y
    simp [f]
  exact ⟨f,fun i => by rw [he,hg]⟩

/-- Simultaneous solvability of an arbitrary row-finite scalar system. -/
theorem linear_compactness (coeff : X → Y →₀ k) (rhs : X → k)
    (h : ∀ s : Finset X, ∃ f : Y → k,
      ∀ i ∈ s, linearCombination k f (coeff i) = rhs i) :
    ∃ f : Y → k, ∀ i, linearCombination k f (coeff i) = rhs i :=
  linear_compactness_vector coeff rhs h

end PeriodFactor
