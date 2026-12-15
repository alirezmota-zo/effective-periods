import PeriodFactor.Split

/-! Scalars, multiplication, and independence in the polynomial factor. -/
namespace PeriodFactor.Transport
open MvPolynomial
open scoped TensorProduct
noncomputable section
variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
  {y : ι → A} (T : Transport y)
  (hf : ∀ t : k, T.rev (algebraMap k A t) = C (algebraMap k A t))

/-- Scalars are fixed by the inverse substitution and belong to the coefficient ring. -/
abbrev coeffs (hf : ∀ t : k, T.rev (algebraMap k A t) = C (algebraMap k A t)) :
    Subalgebra k A :=
  { T.base with algebraMap_mem' := fun t => T.mem_base_of_fixed (hf t) }

def algSplit : MvPolynomial ι (T.coeffs hf) ≃ₐ[k] A :=
  AlgEquiv.ofRingEquiv (f := T.split) (by
    intro t
    exact T.decode_C (algebraMap k (T.coeffs hf) t))

theorem algSplit_X (i : ι) : T.algSplit hf (X i) = y i := T.split_X i

theorem algSplit_map (p : MvPolynomial ι k) :
    T.algSplit hf (MvPolynomial.map (algebraMap k (T.coeffs hf)) p) = aeval y p := by
  exact (eval₂Hom_map_hom (algebraMap k (T.coeffs hf)) y
    (T.coeffs hf).val.toRingHom p).trans (aeval_eq_eval₂Hom y p).symm

/- Evaluation into the target is injective, in arbitrary cardinality. -/
include T hf in
theorem independent [Nontrivial A] :
    Function.Injective (aeval y : MvPolynomial ι k →ₐ[k] A) := by
  intro p q h
  rw [← T.algSplit_map hf, ← T.algSplit_map hf] at h
  exact MvPolynomial.map_injective _ (algebraMap k (T.coeffs hf)).injective
    ((T.algSplit hf).injective h)

/-- The isomorphism on the tensor product, over the given base field. -/
def tensorSplit : ((T.coeffs hf) ⊗[k] MvPolynomial ι k) ≃ₐ[k] A :=
  ((algebraTensorAlgEquiv k (T.coeffs hf)).restrictScalars k).trans (T.algSplit hf)

/-- The isomorphism is the specified multiplication map. -/
theorem tensorSplit_tmul (r : T.coeffs hf) (p : MvPolynomial ι k) :
    T.tensorSplit hf (r ⊗ₜ[k] p) = (r : A) * aeval y p := by
  change T.algSplit hf (algebraTensorAlgEquiv k (T.coeffs hf) (r ⊗ₜ[k] p)) = _
  rw [algebraTensorAlgEquiv_tmul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_mul, T.algSplit_map hf]
  exact congrArg (fun a => a * aeval y p) (T.decode_C r)

include hf in
theorem factorization {τ : A} (hτ : T.rev τ = C τ) :
    ∃ R : Subalgebra k A, τ ∈ R ∧
      ∃ e : (R ⊗[k] MvPolynomial ι k) ≃ₐ[k] A,
        ∀ (r : R) (p : MvPolynomial ι k), e (r ⊗ₜ[k] p) = (r : A) * aeval y p :=
  ⟨T.coeffs hf, T.mem_base_of_fixed hτ, T.tensorSplit hf, T.tensorSplit_tmul hf⟩

end
end PeriodFactor.Transport
