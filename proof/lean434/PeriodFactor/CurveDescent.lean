import PeriodFactor.Away
import PeriodFactor.CoefficientDescent
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Descent of a polynomial path from its scalar specializations

A single path in a larger coefficient domain yields the curve over the
localized ring when sufficiently many specializations land in its image.
It suffices to test a generating set of the source algebra. The set of
good evaluation points can be chosen independently for each generator.
-/

noncomputable section
namespace PeriodFactor
open Polynomial

section
variable {k A V D : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing V] [Algebra k V] [CommRing D] [Algebra k D]

/-- Recover the whole polynomial algebra map over a smaller ring from the
values of the generators at infinitely many scalar points. -/
theorem lift_of_generator_evaluations (G : A →ₐ[k] Polynomial D)
    (e : V →ₐ[k] D) (he : Function.Injective e)
    {S : Set A} (hS : Algebra.adjoin k S = ⊤)
    (h : ∀ a ∈ S, ∃ s : Set k, s.Infinite ∧ ∀ x ∈ s,
      (G a).eval (algebraMap k D x) ∈ Set.range e) :
    ∃ H : A →ₐ[k] Polynomial V, ∀ a, (H a).map e.toRingHom = G a := by
  let p := Polynomial.mapAlgHom e
  have hp : Function.Injective p := Polynomial.map_injective e.toRingHom he
  have hgen : Algebra.adjoin k S ≤ p.range.comap G := by
    apply Algebra.adjoin_le
    intro a ha
    obtain ⟨s,hs,hx⟩ := h a ha
    change ∃ q : Polynomial V, q.map e.toRingHom = G a
    apply (Polynomial.mem_lifts _).mp
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    exact coeff_mem_of_eval_mem (G a) (LinearMap.range e.toLinearMap) hs hx
  have hG (a : A) : ∃ q, p q = G a :=
    hgen (show a ∈ Algebra.adjoin k S by rw [hS]; exact Algebra.mem_top)
  choose H hH using hG
  refine ⟨{ toFun := H
            map_one' := hp (by rw [hH,map_one,map_one])
            map_zero' := hp (by rw [hH,map_zero,map_zero])
            map_add' := fun a b => hp (by rw [hH,map_add,map_add,hH,hH])
            map_mul' := fun a b => hp (by rw [hH,map_mul,map_mul,hH,hH])
            commutes' := fun c => hp (by rw [hH,AlgHom.commutes,AlgHom.commutes]) },
    hH⟩
end

namespace CM.Paths
open LocalizedContraction

variable {k A Ω D I Γ : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing Ω]
    [Algebra k Ω] [CommRing D] [IsDomain D] [Algebra k D] {τ : A}

def localCurveOfGeneratorEvaluations (F : Paths k D I Γ τ) (u : Γ)
    (e : Curve.Over k Ω τ →ₐ[k] D) (he : Function.Injective e)
    (hj : ∀ a, F.ι a = e (j k Ω τ a))
    {S : Set A} (hS : Algebra.adjoin k S = ⊤)
    (hH : ∀ a ∈ S, ∃ s : Set k, s.Infinite ∧ ∀ x ∈ s,
      (F.T u a).eval (algebraMap k D x) ∈ Set.range e) :
    Curve.LocalCurve k Ω τ := by
  let G : A →ₐ[k] Polynomial D := { F.T u with
    commutes' := by
      intro c
      by_cases hc : c = 0
      · simp [hc]
      change F.T u (algebraMap k A c) = _
      rw [F.unit_constant u ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k A)),hj,
        AlgHom.commutes,AlgHom.commutes,Polynomial.algebraMap_apply] }
  let h := lift_of_generator_evaluations G e he hS hH
  let H := h.choose
  have hmap (a : A) : (H a).map e.toRingHom = F.T u a := h.choose_spec a
  refine ⟨H, ?_, ?_⟩
  · intro a
    apply he
    change e.toRingHom ((H a).eval 1) = e (j k Ω τ a)
    rw [← Polynomial.eval_map_apply, map_one, hmap, F.at_one, hj]
  · apply Polynomial.map_injective e.toRingHom he
    rw [hmap, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.C_mul_X_eq_monomial, show F.T u τ = _ from F.scale_tau u, hj]
    rfl

def localCurveOfEvaluations (F : Paths k D I Γ τ) (u : Γ)
    (e : Curve.Over k Ω τ →ₐ[k] D) (he : Function.Injective e)
    (hj : ∀ a, F.ι a = e (j k Ω τ a))
    (hH : ∀ a : A, ∃ s : Set k, s.Infinite ∧ ∀ x ∈ s,
      (F.T u a).eval (algebraMap k D x) ∈ Set.range e) :
    Curve.LocalCurve k Ω τ :=
  F.localCurveOfGeneratorEvaluations u e he hj (S := Set.univ) (Algebra.adjoin_univ k A)
    (fun a _ => hH a)

end CM.Paths

namespace Numbers
open LocalizedContraction
variable {Ω D I : Type} [CommRing Ω] [Algebra k Ω] [CommRing D] [IsDomain D] [Algebra k D]

/-- For numerical periods it is enough to test the defining rational
integrals at the inclusion index. -/
def localCurveOfIntegralEvaluations (F : CM.Paths k D I Galois.Γ tau)
    (e : Curve.Over k Ω tau →ₐ[k] D) (he : Function.Injective e)
    (hj : ∀ a, F.ι a = e (j k Ω tau a))
    (hH : ∀ a : P, (a : ℂ) ∈ generators → ∃ s : Set k, s.Infinite ∧ ∀ x ∈ s,
      (F.T Galois.inclusion a).eval (algebraMap k D x) ∈ Set.range e) :
    Curve.LocalCurve k Ω tau :=
  F.localCurveOfGeneratorEvaluations Galois.inclusion e he hj
    (S := {a : P | (a : ℂ) ∈ generators}) (Algebra.adjoin_adjoin_coe_preimage (s := generators))
    hH

/-- The number of tests on each defining integral can be finite. It suffices
to exceed the degree of the corresponding orbit polynomial. -/
def localCurveOfFiniteTests (F : CM.Paths k D I Galois.Γ tau)
    (e : Curve.Over k Ω tau →ₐ[k] D) (he : Function.Injective e)
    (hj : ∀ a, F.ι a = e (j k Ω tau a))
    (hH : ∀ a : P, (a : ℂ) ∈ generators → ∃ s : Finset k,
      (F.T Galois.inclusion a).natDegree < s.card ∧ ∀ x ∈ s,
      (F.T Galois.inclusion a).eval (algebraMap k D x) ∈ Set.range e) :
    Curve.LocalCurve k Ω tau := by
  refine localCurveOfIntegralEvaluations F e he hj ?_
  intro a ha
  obtain ⟨s,hs,hx⟩ := hH a ha
  have hl : F.T Galois.inclusion a ∈ Polynomial.lifts e.toRingHom :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr
      (coeff_mem_of_many_eval_mem _ (LinearMap.range e.toLinearMap) hs hx)
  obtain ⟨q,hq⟩ := (Polynomial.mem_lifts _).mp hl
  refine ⟨Set.univ,Set.infinite_univ,?_⟩
  intro x _
  refine ⟨q.eval (algebraMap k (Curve.Over k Ω tau) x), ?_⟩
  rw [← hq]
  have hh := Polynomial.eval_map_apply (p := q) e.toRingHom
    (algebraMap k (Curve.Over k Ω tau) x)
  rw [show e.toRingHom (algebraMap k (Curve.Over k Ω tau) x) = _ from e.commutes x] at hh
  exact hh.symm

end Numbers
end PeriodFactor
