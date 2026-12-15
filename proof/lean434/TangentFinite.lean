import PeriodFactor.GradedTest

/-!
# Finite responses from individual tangent spaces

One finite-dimensional space is allowed for each algebra generator. Its
dimension may depend on the generator. The grading is applied only after
the tangent bound has been extended to the coefficients of each input.
-/

noncomputable section
namespace PeriodFactor.Moving.Grading
open Polynomial
variable {k A I : Type*} [Field k] [CommRing A] [Algebra k A]

private def controlled (k : Type*) [Field k] [Algebra k A] (x : I → A) : Prop :=
  ∃ V : Submodule k A, FiniteDimensional k V ∧ ∀ i, x i ∈ V

private theorem controlled_zero :
    controlled k (fun _ : I => (0 : A)) :=
  ⟨⊥,inferInstance,fun _ => Submodule.zero_mem _⟩

private theorem controlled_add {x y : I → A} (hx : controlled k x) (hy : controlled k y) :
    controlled k (fun i => x i + y i) := by
  obtain ⟨V,hV,hx⟩ := hx
  obtain ⟨W,hW,hy⟩ := hy
  exact ⟨V ⊔ W,inferInstance,fun i => Submodule.add_mem_sup (hx i) (hy i)⟩

private theorem controlled_map {x : I → A} (f : A →ₗ[k] A) (hx : controlled k x) :
    controlled k (fun i => f (x i)) := by
  obtain ⟨V,hV,hx⟩ := hx
  exact ⟨V.map f,inferInstance,fun i => Submodule.mem_map_of_mem (hx i)⟩

private theorem controlled_sum {J : Type*} (S : Finset J) (v : J → I → A)
    (hv : ∀ j, controlled k (v j)) : controlled k (fun i => ∑ j ∈ S, v j i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact controlled_zero
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact controlled_add (hv a) ih

theorem finite_tangent_of_adjoin (T : I → A →ₐ[k] A[X])
    (one : ∀ i a, (T i a).eval 1 = a) {S : Set A}
    (h : ∀ a ∈ S, ∃ V : Submodule k A, FiniteDimensional k V ∧ ∀ i, tangent (T i) a ∈ V)
    {a : A} (ha : a ∈ Algebra.adjoin k S) :
    ∃ V : Submodule k A, FiniteDimensional k V ∧ ∀ i, tangent (T i) a ∈ V := by
  apply Algebra.adjoin_induction (p := fun a _ => controlled k (fun i => tangent (T i) a))
    h _ _ _ ha
  · intro r
    simp only [tangent_apply,AlgHom.commutes,Polynomial.algebraMap_apply,derivative_C,eval_zero]
    exact controlled_zero
  · intro x y _ _ hx hy
    simp only [map_add]
    exact controlled_add hx hy
  · intro x y _ _ hx hy
    have e : (fun i => tangent (T i) (x*y)) =
        fun i => x * tangent (T i) y + tangent (T i) x * y :=
      funext fun i => tangent_mul (T i) (one i) x y
    rw [e]
    exact controlled_add (controlled_map (LinearMap.mulLeft k x) hy)
      (controlled_map (LinearMap.mulRight k y) hx)

theorem finite_tangent_of_generators (T : I → A →ₐ[k] A[X])
    (one : ∀ i a, (T i a).eval 1 = a) {S : Set A} (gen : Algebra.adjoin k S = ⊤)
    (h : ∀ a ∈ S, ∃ V : Submodule k A, FiniteDimensional k V ∧ ∀ i, tangent (T i) a ∈ V)
    (a : A) : ∃ V : Submodule k A, FiniteDimensional k V ∧ ∀ i, tangent (T i) a ∈ V :=
  finite_tangent_of_adjoin T one h (by rw [gen]; exact Algebra.mem_top)

private theorem controlled_part (G : Grading k A) (T : I → A →ₐ[k] A[X])
    (h : ∀ a, ∃ V : Submodule k A, FiniteDimensional k V ∧ ∀ i, tangent (T i) a ∈ V)
    (n : ℕ) (a : A) : controlled k (fun i => G.part n (tangent (T i)) a) := by
  have e : (fun i => G.part n (tangent (T i)) a) =
      (fun i => ∑ j ∈ (G.H a).support, G.part n (tangent (T i)) ((G.H a).coeff j)) :=
    funext fun i => by rw [← map_sum,G.decompose]
  rw [e]
  refine controlled_sum (G.H a).support
    (fun j i => G.part n (tangent (T i)) ((G.H a).coeff j)) ?_
  intro j
  simp only [G.part_at n _ (G.graded a j)]
  by_cases hj : n ≤ j
  · simp only [if_pos hj]
    let f : A →ₗ[k] A := ((lcoeff A (j-n)).restrictScalars k).comp G.H.toLinearMap
    exact controlled_map (x := fun i => tangent (T i) ((G.H a).coeff j))
      f (h ((G.H a).coeff j))
  · simp only [if_neg hj]
    exact controlled_zero

/-- Degree projection preserves pointwise finite-dimensionality. This
argument does not require a normalization at the parameter one. -/
theorem finite_response (G : Grading k A) (T : I → A →ₐ[k] A[X])
    (h : ∀ a, ∃ V : Submodule k A, FiniteDimensional k V ∧ ∀ i, tangent (T i) a ∈ V)
    (s : ℕ) (a : A) : FiniteDimensional k (LinearMap.range (G.response T s a)) := by
  obtain ⟨V,hV,hv⟩ := controlled_part G T h (s+1) a
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  rintro _ ⟨c,rfl⟩
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact V.zero_mem
  | add x y hx hy => rw [map_add]; exact V.add_mem hx hy
  | single i r =>
    rw [← Finsupp.smul_single_one,map_smul,response_single]
    exact V.smul_mem r (hv i)

theorem finite_response_of_generators (G : Grading k A) (T : I → A →ₐ[k] A[X])
    (one : ∀ i a, (T i a).eval 1 = a) {S : Set A} (gen : Algebra.adjoin k S = ⊤)
    (h : ∀ a ∈ S, ∃ V : Submodule k A, FiniteDimensional k V ∧ ∀ i, tangent (T i) a ∈ V)
    (s : ℕ) (a : A) : FiniteDimensional k (LinearMap.range (G.response T s a)) :=
  finite_response G T (finite_tangent_of_generators T one gen h) s a

/-- A finite-dimensional bound on the polynomial images themselves
is enough. Differentiating and evaluating at one is linear. -/
theorem finite_tangent_of_paths (T : I → A →ₐ[k] A[X]) (a : A)
    (h : ∃ W : Submodule k A[X], FiniteDimensional k W ∧ ∀ i, T i a ∈ W) :
    ∃ V : Submodule k A, FiniteDimensional k V ∧ ∀ i, tangent (T i) a ∈ V := by
  obtain ⟨W,hW,hw⟩ := h
  let f := ((leval (1 : A)).comp derivative).restrictScalars k
  exact ⟨W.map f,inferInstance,fun i => Submodule.mem_map_of_mem (hw i)⟩

theorem finite_response_of_paths (G : Grading k A) (T : I → A →ₐ[k] A[X])
    (one : ∀ i a, (T i a).eval 1 = a) {S : Set A} (gen : Algebra.adjoin k S = ⊤)
    (h : ∀ a ∈ S, ∃ W : Submodule k A[X], FiniteDimensional k W ∧ ∀ i, T i a ∈ W)
    (s : ℕ) (a : A) : FiniteDimensional k (LinearMap.range (G.response T s a)) :=
  finite_response_of_generators G T one gen (fun x hx => finite_tangent_of_paths T x (h x hx)) s a

/-- In particular, each generator may have its own finite list of images. -/
theorem finite_response_of_finite_images (G : Grading k A) (T : I → A →ₐ[k] A[X])
    (one : ∀ i a, (T i a).eval 1 = a) {S : Set A} (gen : Algebra.adjoin k S = ⊤)
    (h : ∀ a ∈ S, (Set.range fun i => T i a).Finite)
    (s : ℕ) (a : A) : FiniteDimensional k (LinearMap.range (G.response T s a)) :=
  finite_response_of_paths G T one gen (fun x hx =>
    ⟨Submodule.span k (Set.range fun i => T i x),FiniteDimensional.span_of_finite k (h x hx),
      fun i => Submodule.subset_span ⟨i,rfl⟩⟩) s a

end PeriodFactor.Moving.Grading
