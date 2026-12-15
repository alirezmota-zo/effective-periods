import PeriodFactor.Invariant
import PeriodFactor.Galois
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# A geometric test for scalar ratios

A finite path uses specializations of the given polynomial curves. Intermediate
points must be injective so that rational functions can be compared along a
path. The endpoint may be singular. The separation criterion asks whether the
pairs of the initial point and these endpoints detect every element of the
tensor square. There is no hypothesis about eigenspaces or invariant rational
functions in this criterion.

The proofs work with arbitrary target fields. In the numerical application one
can take the original inclusion into the complex numbers as the initial point.
-/

noncomputable section
namespace PeriodFactor.CM
open Polynomial TensorProduct
variable {A k D I X L : Type*} [CommRing A] [Field k] [Algebra k A]
  [CommRing D] [Field L] [Algebra k L]

/-- Finite paths consisting of specializations of the polynomial curves.
For a T step the coefficient map to L must extend the preceding point. -/
inductive Reach (j : A →ₐ[k] L) (ι : A →+* D)
    (U : I → A →+* Polynomial A) (T : X → A →+* Polynomial D) : (A →ₐ[k] L) → Prop
  | start : Reach j ι U T j
  | add {f g} (prev : Reach j ι U T f) (hf : Function.Injective f) (i : I) (t : L)
      (h : ∀ a, (U i a).eval₂ f.toRingHom t = (g : A →ₐ[k] L) a) : Reach j ι U T g
  | scale {f g} (prev : Reach j ι U T f) (hf : Function.Injective f) (x : X)
      (v : D →+* L) (hv : ∀ a, v (ι a) = f a) (t : L)
      (h : ∀ a, (T x a).eval₂ v t = (g : A →ₐ[k] L) a) : Reach j ι U T g

def OrbitDense (j : A →ₐ[k] L) (ι : A →+* D)
    (U : I → A →+* Polynomial A) (T : X → A →+* Polynomial D) : Prop :=
  ∀ z : A ⊗[k] A, (∀ g, Reach j ι U T g →
    Algebra.TensorProduct.lift j g (fun _ _ => Commute.all _ _) z = 0) → z = 0

variable {j : A →ₐ[k] L} {ι : A →+* D} {U : I → A →+* Polynomial A}
  {T : X → A →+* Polynomial D} {a b : A}

private lemma propagate {f g : A →ₐ[k] L} (hb : b ≠ 0)
    (hf : Function.Injective f) (ih : j a * f b = j b * f a)
    (h : g a * f b = g b * f a) : j a * g b = j b * g a := by
  apply mul_right_cancel₀ ((map_ne_zero_iff f hf).mpr hb)
  calc
    j a * g b * f b = j a * f b * g b := mul_right_comm _ _ _
    _ = j b * g a * f b := by rw [ih,mul_assoc,mul_assoc,h,mul_comm (f a)]

theorem Reach.cross {g : A →ₐ[k] L} (p : Reach j ι U T g) (hb : b ≠ 0)
    (hu : ∀ i, U i a * C b = U i b * C a)
    (ht : ∀ x, T x a * C (ι b) = T x b * C (ι a)) :
    j a * g b = j b * g a := by
  induction p with
  | start => exact mul_comm _ _
  | @add f g _ hf i t h ih =>
    apply propagate hb hf ih
    have e := congrArg (eval₂RingHom f.toRingHom t) (hu i)
    rw [map_mul,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_C,h,h] at e
    exact e
  | @scale f g _ hf x v hv t h ih =>
    apply propagate hb hf ih
    have e := congrArg (eval₂RingHom v t) (ht x)
    rw [map_mul,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_C,h,h,hv,hv] at e
    exact e

/-- Only a rank-two alternating tensor needs to be tested here. -/
theorem scalar_of_swap (hb : b ≠ 0) (ht : a ⊗ₜ[k] b = b ⊗ₜ[k] a) :
    ∃ u : k, a = algebraMap k A u * b := by
  classical
  let e := Module.Free.chooseBasis k A
  have hz : e.repr b ≠ 0 := (map_ne_zero_iff _ e.repr.injective).mpr hb
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hz
  change e.repr b i ≠ 0 at hi
  have h := congrArg (fun z : A ⊗[k] A => equivFinsuppOfBasisLeft e z i) ht
  simp only [equivFinsuppOfBasisLeft_apply_tmul_apply] at h
  refine ⟨(e.repr b i)⁻¹ * e.repr a i, ?_⟩
  rw [← Algebra.smul_def,mul_smul,h,inv_smul_smul₀ hi]

theorem OrbitDense.ratioTest (hd : OrbitDense j ι U T) : RatioTest k ι U T := by
  intro a b _ hb hu ht
  apply scalar_of_swap hb
  apply sub_eq_zero.mp
  apply hd
  intro g hg
  rw [map_sub,Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul,
      sub_eq_zero]
  exact hg.cross hb hu ht

end PeriodFactor.CM

namespace PeriodFactor.Numbers
open Polynomial CM Galois
variable {D I : Type} [Field D] {ι : P →+* D}
  {U : I → P →+* Polynomial P} {T : Γ → P →+* Polynomial D}

/-- Specialization at the actual numerical inclusion of the period algebra. -/
theorem ratioTest_of_complex_orbit (hd : OrbitDense P.val ι U T) : RatioTest k ι U T :=
  hd.ratioTest

/-- A compatible overfield can also supply both the initial point and the
target of the coefficient maps. -/
theorem ratioTest_of_overfield_orbit [Algebra k D]
    (hs : ∀ u, ι (algebraMap k P u) = algebraMap k D u)
    (hd : OrbitDense (⟨ι,hs⟩ : P →ₐ[k] D) ι U T) : RatioTest k ι U T :=
  hd.ratioTest

end PeriodFactor.Numbers
