import PeriodFactor.GradedPart
import PeriodFactor.Numbers
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral polynomials from a single endomorphism on generators

No global basis or uniform finite-dimensional bound is required. The
endomorphism is common to all the finite rows. Multiplication extends the
spectral expansion by adding the nonnegative exponents.
-/

noncomputable section
namespace PeriodFactor.Moving.Grading
open Polynomial Matrix
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

private def decomposes (F : A →ₐ[k] A) (a : A) : Prop :=
  ∃ p : A[X], p.eval 1 = a ∧ ∀ j, F (p.coeff j) = (2:A)^j * p.coeff j

private theorem single_weight {F : A →ₐ[k] A} {a : A} {n : ℕ}
    (h : F a = (2:A)^n * a) : decomposes F a := by
  refine ⟨monomial n a,by simp [eval_monomial],fun j => ?_⟩
  rw [coeff_monomial]
  split
  · subst j; exact h
  · simp

private theorem sum_weight {F : A →ₐ[k] A} {a b : A}
    (ha : decomposes F a) (hb : decomposes F b) : decomposes F (a+b) := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  exact ⟨p+q,by rw [eval_add,hp,hq],fun j => by rw [coeff_add,map_add,ep,eq,mul_add]⟩

private theorem prod_weight {F : A →ₐ[k] A} {a b : A}
    (ha : decomposes F a) (hb : decomposes F b) : decomposes F (a*b) := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  refine ⟨p*q,by rw [eval_mul,hp,hq],fun j => ?_⟩
  rw [coeff_mul,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_mul,ep,eq,← Finset.mem_antidiagonal.mp hu,pow_add,mul_mul_mul_comm]

theorem exists_poly_of_span (F : A →ₐ[k] A) {W : Set A}
    (hw : ∀ w ∈ W, ∃ j : ℕ, F w = (2:A)^j * w) {a : A} (ha : a ∈ Submodule.span k W) :
    ∃ p : A[X], p.eval 1 = a ∧ ∀ j, F (p.coeff j) = (2:A)^j * p.coeff j := by
  apply Submodule.span_induction (p := fun a _ => decomposes F a) _ _ _ _ ha
  · intro w h
    obtain ⟨_,e⟩ := hw w h
    exact single_weight e
  · exact single_weight (n := 0) (by simp)
  · intro x y _ _ hx hy
    exact sum_weight hx hy
  · intro c x _ hx
    rw [Algebra.smul_def]
    exact prod_weight (single_weight (n := 0) (by simp)) hx

theorem exists_poly_of_generators (F : A →ₐ[k] A) {S : Set A}
    (gen : Algebra.adjoin k S = ⊤)
    (h : ∀ a ∈ S, ∃ W : Set A, (∀ w ∈ W, ∃ j : ℕ, F w = (2:A)^j * w) ∧
      a ∈ Submodule.span k W) (a : A) :
    ∃ p : A[X], p.eval 1 = a ∧ ∀ j, F (p.coeff j) = (2:A)^j * p.coeff j := by
  have ha : a ∈ Algebra.adjoin k S := by rw [gen]; exact Algebra.mem_top
  apply Algebra.adjoin_induction (p := fun a _ => decomposes F a) _ _ _ _ ha
  · intro x hx
    obtain ⟨_,hw,he⟩ := h x hx
    exact exists_poly_of_span F hw he
  · intro c
    exact single_weight (n := 0) (by simp)
  · intro x y _ _ hx hy
    exact sum_weight hx hy
  · intro x y _ _ hx hy
    exact prod_weight hx hy

/-- The action on a finite row is diagonalizable over the scalar field.
The change of basis U has a right inverse V, and R U = U diag(2^d). -/
def RowEntry (F : A →ₐ[k] A) (x : A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (r : ι → A)
    (R U V : Matrix ι ι k) (d : ι → ℕ) (j : ι),
    x = r j ∧ F ∘ r = r ᵥ* R.map (algebraMap k A) ∧
    U * V = 1 ∧ R * U = U * diagonal (fun i => (2:k)^d i)

def weightSet (F : A →ₐ[k] A) : Set A := {w | ∃ j : ℕ, F w = (2:A)^j * w}

theorem row_mem_span {F : A →ₐ[k] A} {x : A} (hx : RowEntry F x) :
    x ∈ Submodule.span k (weightSet F) := by
  obtain ⟨ι,fi,di,r,R,U,V,d,j,rfl,hr,hi,he⟩ := hx
  let f := algebraMap k A
  let y := r ᵥ* U.map f
  have hy (i : ι) : y i ∈ weightSet F := by
    refine ⟨d i,?_⟩
    have hm : (U.map f).map F.toRingHom = U.map f := by
      apply Matrix.ext
      intro u v
      exact F.commutes (U u v)
    change F.toRingHom ((r ᵥ* U.map f) i) = _
    rw [RingHom.map_vecMul,hm]
    change ((F ∘ r ᵥ* U.map f) i) = _
    rw [hr,vecMul_vecMul,← Matrix.map_mul,he,Matrix.map_mul,
        diagonal_map (map_zero _),← vecMul_vecMul,vecMul_diagonal,map_pow,map_ofNat,mul_comm]
  have hy' : y ᵥ* V.map f = r := by
    rw [show y = r ᵥ* U.map f from rfl,vecMul_vecMul,← Matrix.map_mul,hi,
      Matrix.map_one f (map_zero _) (map_one _),vecMul_one]
  rw [← hy']
  change (∑ i, y i * f (V i j)) ∈ _
  apply Submodule.sum_mem
  intro i _
  rw [mul_comm]
  exact (Algebra.smul_def (V i j) (y i)) ▸
    (Submodule.span k (weightSet F)).smul_mem (V i j) (Submodule.subset_span (hy i))

theorem span_of_rows (F : A →ₐ[k] A) {x : A}
    (hx : x ∈ Submodule.span k {y | RowEntry F y}) :
    ∃ W : Set A, (∀ w ∈ W, ∃ j : ℕ, F w = (2:A)^j * w) ∧ x ∈ Submodule.span k W := by
  refine ⟨weightSet F,fun _ hw => hw,?_⟩
  have h : Submodule.span k {y | RowEntry F y} ≤ Submodule.span k (weightSet F) :=
    Submodule.span_le.mpr (fun _ hy => row_mem_span hy)
  exact h hx

open PeriodFactor.Numbers in
theorem exists_poly_of_integral_rows (F : P →ₐ[Numbers.k] P)
    (h : ∀ x : P, (x : ℂ) ∈ generators → x ∈ Submodule.span Numbers.k {y | RowEntry F y})
    (a : P) :
    ∃ p : P[X], p.eval 1 = a ∧ ∀ j, F (p.coeff j) = (2:P)^j * p.coeff j :=
  exists_poly_of_generators F (S := {x : P | (x : ℂ) ∈ generators})
    (Algebra.adjoin_adjoin_coe_preimage (s := generators)) (fun x hx => span_of_rows F (h x hx)) a

end PeriodFactor.Moving.Grading
