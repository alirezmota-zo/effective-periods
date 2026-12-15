import PeriodFactor.LocalExp
import PeriodFactor.Split
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.Separable

/-!
# Polynomial transport from a derivation

The parameters form an arbitrary type. One derivation on the polynomial
algebra handles all the parameters at once, so separate commutation and
finite support hypotheses are unnecessary. The algebraic scalars are fixed
by separability. The final criterion checks local nilpotence only on a
generating family, by induction over a well-founded order.
-/

namespace PeriodFactor
open MvPolynomial LocalExp
noncomputable section

variable {A σ : Type*} [CommRing A] [Algebra ℚ A]

/-- An infinitesimal change in the coordinates with polynomial parameters. -/
structure Pencil (y : σ → A) (τ : A) where
  D : Module.End ℚ (MvPolynomial σ A)
  leibniz : Leibniz D
  nil : ∀ p, Dies D p
  killsX : ∀ i, D (X i) = 0
  slice : ∀ i, D (C (y i)) = X i
  tate : D (C τ) = 0

namespace Pencil

variable {y : σ → A} {τ : A} (p : Pencil y τ)

def forward : MvPolynomial σ A →+* MvPolynomial σ A :=
  LocalExp.hom p.leibniz p.nil

def backward : MvPolynomial σ A →+* MvPolynomial σ A :=
  LocalExp.hom p.leibniz.neg fun a => (p.nil a).neg_op

omit [Algebra ℚ A] in
theorem eval₂_eq {f : MvPolynomial σ A →+* MvPolynomial σ A} (h : ∀ i, f (X i) = X i) :
    eval₂Hom (f.comp C) X = f := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [eval₂Hom_C,RingHom.comp_apply]
  · intro i
    rw [eval₂Hom_X',h]

/-- Both changes of variables and both cancellation equations are consequences
of the infinitesimal data. -/
def transport : Transport y where
  fwd := p.forward.comp C
  rev := p.backward.comp C
  shift i := by
    change value p.D (C (y i)) = _
    rw [order_two (by rw [p.slice,p.killsX]),p.slice]
  unshift i := by
    change value (-p.D) (C (y i)) = _
    rw [order_two (by simp [p.slice,p.killsX])]
    simp [p.slice,sub_eq_add_neg]
  cancel₁ a := by
    have h (i : σ) : p.backward (X i) = X i :=
      LocalExp.fixed (D := -p.D) (by simp [p.killsX])
    rw [eval₂_eq h]
    exact LocalExp.reverse (p.nil _)
  cancel₂ a := by
    have h (i : σ) : p.forward (X i) = X i := LocalExp.fixed (p.killsX _)
    rw [eval₂_eq h]
    have he := LocalExp.reverse (p.nil (C a)).neg_op
    rw [neg_neg] at he
    exact he

theorem fixed_tau : p.transport.rev τ = C τ :=
  LocalExp.fixed (D := -p.D) (by simp [p.tate])

end Pencil

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsSeparable ℚ K]

/-- Differentiate a separable equation over ℚ. The derivative at the root
is a unit after any change of rings. -/
theorem LocalExp.Leibniz.kills_scalar {D : Module.End ℚ A} (h : Leibniz D)
    (f : K →ₐ[ℚ] A) (c : K) : D (f c) = 0 := by
  let d : Derivation ℚ A A := Derivation.mk' D fun a b => by
    rw [smul_eq_mul,smul_eq_mul,mul_comm b,h a b]
  have hu := (Algebra.IsSeparable.isSeparable ℚ c).aeval_derivative_ne_zero
    (minpoly.aeval ℚ c)
  have he := d.map_aeval (minpoly ℚ c) (f c)
  rw [Polynomial.aeval_algHom,AlgHom.comp_apply,AlgHom.comp_apply,
    minpoly.aeval,map_zero,map_zero,smul_eq_mul] at he
  exact ((isUnit_iff_ne_zero.mpr hu).map f).mul_right_eq_zero.mp he.symm

variable [Algebra K A]

theorem Pencil.fixed {y : σ → A} {τ : A} (p : Pencil y τ) (c : K) :
    p.transport.rev (algebraMap K A c) = C (algebraMap K A c) := by
  have h : p.D (C (algebraMap K A c)) = 0 :=
    p.leibniz.kills_scalar (IsScalarTower.toAlgHom ℚ K (MvPolynomial σ A)) c
  exact LocalExp.fixed (D := -p.D) (by simp [h])

namespace LocalExp
variable {D : Module.End ℚ A}

theorem Dies.of_zero {x : A} (h : D x = 0) : Dies D x := ⟨1,by simpa using h⟩

theorem Dies.of_step {x : A} (h : Dies D (D x)) : Dies D x := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,by rw [pow_succ,Module.End.mul_apply,hn]⟩

theorem Leibniz.dies_adjoin (h : Leibniz D) {s : Set A} (hs : ∀ a ∈ s, Dies D a)
    {b : A} (hb : b ∈ Algebra.adjoin K s) : Dies D b := by
  induction hb using Algebra.adjoin_induction with
  | mem a ha => exact hs a ha
  | algebraMap r =>
    exact Dies.of_zero (h.kills_scalar (IsScalarTower.toAlgHom ℚ K A) r)
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact (product h hx hy).1

/-- Generator-wise triangularity implies local nilpotence. Products of
arbitrarily many smaller generators are allowed at a single step. -/
theorem Leibniz.triangular (h : Leibniz D)
    {ι Λ : Type*} [LT Λ] [WellFoundedLT Λ]
    (g : ι → A) (r : ι → Λ) (hg : Algebra.adjoin K (Set.range g) = ⊤)
    (lower : ∀ i, D (g i) ∈ Algebra.adjoin K (g '' {j | r j < r i})) :
    ∀ a, Dies D a := by
  have aux (i : ι) : Dies D (g i) := by
    induction i using (InvImage.wf r wellFounded_lt).induction with
    | h i ih =>
      apply Dies.of_step
      apply h.dies_adjoin _ (lower i)
      rintro _ ⟨j,hj,rfl⟩
      exact ih j hj
  intro a
  refine h.dies_adjoin (s := Set.range g) (K := K) ?_ (by rw [hg]; trivial)
  rintro _ ⟨i,rfl⟩
  exact aux i

end LocalExp

end
end PeriodFactor
