import PeriodFactor.Target
import PeriodFactor.ScalarProjection

/-!
# From scalar-extended polynomial actions to the numerical comparison

The coefficient ring of the polynomial actions may be any scalar extension
of the numerical period ring by an integral domain over the algebraic numbers.
We prove that taking its fraction field preserves all of the torus data and
provides the projection required by the numerical comparison. This construction
does not supply the polynomial actions or the coordinate systems themselves.
-/

noncomputable section

namespace PeriodFactor.CM.Torus
open Polynomial
variable {A k R D X I : Type*} [CommRing A] [Field k] [Algebra k A] [CommRing R]
    [CommRing D] {τ : A}

/-- Transport the positive gradings through an injective change of coefficient
rings. The additive families and all representatives stay in A. -/
def mapCoefficients (F : Torus k R I X τ) (e : R →+* D) (he : Function.Injective e) :
    Torus k D I X τ where
  c := F.c
  invol := F.invol
  e := F.e
  orient := F.orient
  ok := F.ok
  const_ok := F.const_ok
  add_ok := F.add_ok
  sub_ok := F.sub_ok
  layer_ok := F.layer_ok
  μ := F.μ
  zero := F.zero
  tate := F.tate
  nz := F.nz
  mul := F.mul
  U := F.U
  at_zero := F.at_zero
  fix_tate := F.fix_tate
  fixed_span := F.fixed_span
  ι := e.comp F.ι
  embedding := he.comp F.embedding
  T := fun x => (Polynomial.mapRingHom e).comp (F.T x)
  at_one := by
    intro x a
    change ((F.T x a).map e).eval 1 = e (F.ι a)
    rw [← map_one e, Polynomial.eval_map_apply, F.at_one]
  scale := by
    intro w n hn hw x
    change (F.T x (F.μ n)).map e = monomial (n x) (e (F.ι (F.μ n)))
    rw [F.scale hn hw, Polynomial.map_monomial]

end PeriodFactor.CM.Torus

/-- The embedding into a coefficient field can always be chosen for a domain. -/
theorem PeriodFactor.coefficientField (k R : Type) [Field k] [CommRing R] [Algebra k R]
    [IsDomain R] : ∃ (D : Type) (_ : Field D) (_ : Algebra k D),
      ∃ e : R →ₐ[k] D, Function.Injective e :=
  ⟨FractionRing R, inferInstance, inferInstance, IsScalarTower.toAlgHom k _ _,
    IsFractionRing.injective R (FractionRing R)⟩

namespace PeriodFactor.Numbers
open scoped TensorProduct
open Galois (Γ)

variable {Ω D I : Type} [CommRing Ω] [Algebra k Ω]
    [Field D] [Algebra k D]

/-- It suffices to control the coefficients for the inclusion index. -/
def Actions.of_embedded_tensor [Nontrivial Ω] (F : CM.Torus k D I Γ tau)
    (hc : F.c = Galois.c) (hok : F.ok = Galois.ok)
    (e : Ω ⊗[k] P →ₐ[k] D) (he : Function.Injective e)
    (hj : ∀ a, F.ι a = e (1 ⊗ₜ[k] a))
    (hH : ∀ a n, (F.T Galois.inclusion a).coeff n ∈ Set.range e) : Actions D I where
  F := F
  complex_conj := hc
  finite_dependence := hok
  scalar := by
    intro c
    rw [hj]
    exact (e.comp (Algebra.TensorProduct.includeRight : P →ₐ[k] Ω ⊗[k] P)).commutes c
  projection := Projection.of_scalar_extension tau e he (fun a => (hj a).symm) hH

/-- No further coefficient condition is needed if the target of all the
polynomial maps is the scalar extension itself. -/
def Actions.of_tensor [Nontrivial Ω] (F : CM.Torus k (Ω ⊗[k] P) I Γ tau)
    (hc : F.c = Galois.c) (hok : F.ok = Galois.ok)
    (hj : ∀ a, F.ι a = 1 ⊗ₜ[k] a) (e : Ω ⊗[k] P →ₐ[k] D) (he : Function.Injective e) :
    Actions D I := by
  refine Actions.of_embedded_tensor (F.mapCoefficients e.toRingHom he) hc hok e he
    (fun a => congrArg e (hj a)) ?_
  intro a n
  exact ⟨(F.T Galois.inclusion a).coeff n, (Polynomial.coeff_map e.toRingHom n).symm⟩

variable [IsDomain Ω] {σ σ' : Type}

/-- Over the algebraically closed scalar field the tensor product is a
domain. Embedding into its fraction field gives the required actions. -/
theorem exists_tensor_actions (F : CM.Torus k (Ω ⊗[k] P) I Γ tau)
    (hc : F.c = Galois.c) (hok : F.ok = Galois.ok)
    (hj : ∀ a, F.ι a = 1 ⊗ₜ[k] a) :
    ∃ (D : Type) (_ : Field D) (_ : Algebra k D), Nonempty (Actions D I) := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  letI : IsDomain (Ω ⊗[k] P) := IdealTransfer.tensor_domain
  obtain ⟨D,hD,hk,e,he⟩ := coefficientField k (Ω ⊗[k] P)
  exact ⟨D,hD,hk,⟨Actions.of_tensor F hc hok hj e he⟩⟩

theorem comparison_of_tensor (F : CM.Torus k (Ω ⊗[k] P) I Γ tau)
    (hc : F.c = Galois.c) (hok : F.ok = Galois.ok)
    (hj : ∀ a, F.ι a = 1 ⊗ₜ[k] a)
    (Q : Coordinates zetaLog σ) (hn : Named Q.y) (Q' : Coordinates iterated σ') :
    ComparisonInput := by
  obtain ⟨D,hD,hk,hA⟩ := exists_tensor_actions F hc hok hj
  exact ⟨D,I,σ,σ',hD,hk,hA,⟨Q,hn⟩,⟨Q'⟩⟩

theorem target_of_tensor (F : CM.Torus k (Ω ⊗[k] P) I Γ tau)
    (hc : F.c = Galois.c) (hok : F.ok = Galois.ok)
    (hj : ∀ a, F.ι a = 1 ⊗ₜ[k] a)
    (Q : Coordinates zetaLog σ) (hn : Named Q.y) (Q' : Coordinates iterated σ') :
    Target :=
  target_of_comparison (comparison_of_tensor F hc hok hj Q hn Q')

end PeriodFactor.Numbers
