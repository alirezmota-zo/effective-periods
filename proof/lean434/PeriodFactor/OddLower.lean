import PeriodFactor.HarmonicInterface
import PeriodFactor.Galois
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # The first two transcendence steps for odd zeta values -/

namespace PeriodFactor.Numbers

/-- The finite hypothesis only uses the three displayed periods. -/
theorem odd_lower_of_three (H : AlgebraicIndependent k
    ![(tau : ℂ), (zetaThree : ℂ), (zetaFive : ℂ)]) :
    Transcendental (Algebra.adjoin k {(tau : ℂ)}) (zetaThree : ℂ) ∧
    Transcendental (Algebra.adjoin k {(tau : ℂ), (zetaThree : ℂ)}) (zetaFive : ℂ) := by
  have h3 := H.transcendental_adjoin (s := {0}) (i := 1) (by decide)
  have h5 := H.transcendental_adjoin (s := {0,1}) (i := 2) (by decide)
  rw [Set.image_singleton] at h3
  rw [Set.image_pair] at h5
  exact ⟨h3,h5⟩

private theorem tau_mem_of_pi {A : Subalgebra k ℂ} (h : (Real.pi : ℂ) ∈ A) :
    (tau : ℂ) ∈ A := by
  rw [coe_tau]
  exact A.mul_mem (A.mul_mem (A.natCast_mem 2) h) (A.algebraMap_mem Galois.i)

theorem odd_lower (H : AlgebraicIndependent k (fun i : Option ℕ =>
    i.elim (Real.pi : ℂ) (fun n => riemannZeta (2*n+3)))) :
    Transcendental (Algebra.adjoin k {(tau : ℂ)}) (zetaThree : ℂ) ∧
    Transcendental (Algebra.adjoin k {(tau : ℂ), (zetaThree : ℂ)}) (zetaFive : ℂ) := by
  have h3 := H.transcendental_adjoin (s := {none}) (i := some 0) (by decide)
  have h5 := H.transcendental_adjoin (s := {none,some 0}) (i := some 1) (by decide)
  rw [Set.image_singleton] at h3
  rw [Set.image_pair] at h5
  change Transcendental (Algebra.adjoin k {(Real.pi : ℂ)}) (Strict.value (.inl 0)) at h3
  change Transcendental (Algebra.adjoin k {(Real.pi : ℂ), Strict.value (.inl 0)})
    (Strict.value (.inl 1)) at h5
  rw [Strict.value3] at h3
  rw [Strict.value3,Strict.value5] at h5
  refine ⟨h3.of_tower_top_of_subalgebra_le (Algebra.adjoin_le ?_),
    h5.of_tower_top_of_subalgebra_le (Algebra.adjoin_le ?_)⟩
  · exact Set.singleton_subset_iff.mpr (tau_mem_of_pi
      (Algebra.subset_adjoin (Set.mem_singleton _)))
  · exact Set.insert_subset (tau_mem_of_pi (Algebra.subset_adjoin (Set.mem_insert _ _)))
      (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)))

end PeriodFactor.Numbers
