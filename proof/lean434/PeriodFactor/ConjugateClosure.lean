import PeriodFactor.Automorphism
import PeriodFactor.MatrixOrbit

/-!
# Specialization inside the closure of a conjugacy orbit

A relation with complex coefficients on every conjugate of a tuple specializes
at each algebraic point of the tuple's locus over the algebraic numbers.
-/

noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion MvPolynomial

section
variable {F E σ : Type*} [Field F] [Field E] [Algebra F E]

/-- Expand a polynomial in finitely many members of a vector space basis of E. -/
private theorem expand {β : Type*} (b : Module.Basis β F E) (f : MvPolynomial σ E) :
    ∃ (s : Finset β) (c : β → MvPolynomial σ F),
      f = ∑ i ∈ s, C (b i) * map (algebraMap F E) (c i) := by
  classical
  let s := f.support.biUnion fun m => (b.repr (f.coeff m)).support
  let c (i : β) : MvPolynomial σ F :=
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (b.coord i) (map_zero _) f.coeff)
  refine ⟨s, c, ?_⟩
  ext m
  have hs : (b.repr (f.coeff m)).support ⊆ s := by
    by_cases hm : m ∈ f.support
    · exact fun i hi => Finset.mem_biUnion.mpr ⟨m, hm, hi⟩
    · rw [notMem_support_iff.mp hm, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  rw [coeff_sum]
  refine (b.linearCombination_repr (f.coeff m)).symm.trans ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs (fun i a => a • b i)
    (fun i _ => zero_smul _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  rfl

end

theorem conj_closure {ι : Type*} {b : ι → ℂ} {a : ι → k} (ha : Point b a)
    (p : MvPolynomial ι ℂ) (h : ∀ σ : ℂ ≃ₐ[k] ℂ, aeval (σ ∘ b) p = 0) :
    aeval (algebraMap k ℂ ∘ a) p = 0 := by
  let e := Module.Free.chooseBasis k ℂ
  obtain ⟨s,f,rfl⟩ := expand e p
  have h0 : ∀ i ∈ s, aeval b (f i) = 0 := by
    apply aut_columns e.linearIndependent s (fun i => aeval b (f i))
    intro σ
    refine Eq.trans ?_ (h σ)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, Algebra.algebraMap_self_apply, aeval_map_algebraMap]
    exact congrArg (e i * ·) (comp_aeval_apply b σ.toAlgHom (f i))
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_mul, aeval_map_algebraMap, aeval_algebraMap_apply ℂ a (f i), ha _ (h0 i hi),
    map_zero, mul_zero]

end PeriodFactor.Numbers
