import PeriodFactor.Application
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Coordinates from shifts at algebraic points

Every individual orbit must agree on algebraic points with some finite
polynomial. Extensionality on this grid makes the representatives into a
single ring homomorphism. The pointwise inverse identities then hold as
polynomial identities. No addition law on the maps is required.
-/

namespace PeriodFactor.Numbers
open MvPolynomial
noncomputable section

structure PointShifts {σ : Type} (y : σ → P) where
  f : (σ → k) → P →ₐ[k] P
  fixed : ∀ u, f u tau = tau
  shift : ∀ u i, f u (y i) = y i + algebraMap k P (u i)
  cancel : ∀ u a, f (-u) (f u a) = a
  poly : ∀ a, ∃ p : MvPolynomial σ P, ∀ u : σ → k,
    eval (fun i => algebraMap k P (u i)) p = f u a

namespace PointShifts

variable {σ : Type} {y : σ → P} (S : PointShifts y)

private def point (u : σ → k) (i : σ) : P := algebraMap k P (u i)

private theorem grid {p q : MvPolynomial σ P}
    (h : ∀ u : σ → k, eval (point u) p = eval (point u) q) : p = q := by
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap k P))
    (fun _ => Set.infinite_range_of_injective (algebraMap k P).injective)
  intro x hx
  choose u hu using fun i => hx i (Set.mem_univ i)
  have e : point u = x := funext hu
  rw [← e,h]

set_option synthInstance.maxHeartbeats 200000 in
private def forward : P →+* MvPolynomial σ P where
  toFun a := (S.poly a).choose
  map_zero' := by
    apply grid
    intro u
    exact ((S.poly 0).choose_spec u).trans (by rw [map_zero,map_zero])
  map_one' := by
    apply grid
    intro u
    exact ((S.poly 1).choose_spec u).trans (by rw [map_one,map_one])
  map_add' a b := by
    apply grid
    intro u
    exact ((S.poly (a+b)).choose_spec u).trans (by
      rw [map_add,map_add,← (S.poly a).choose_spec u,← (S.poly b).choose_spec u]; rfl)
  map_mul' a b := by
    apply grid
    intro u
    exact ((S.poly (a*b)).choose_spec u).trans (by
      rw [map_mul,map_mul,← (S.poly a).choose_spec u,← (S.poly b).choose_spec u]; rfl)

private theorem forward_eval (u : σ → k) (a : P) :
    eval (point u) (S.forward a) = S.f u a := (S.poly a).choose_spec u

private def backward : P →+* MvPolynomial σ P :=
  (eval₂Hom C (fun i => -X i)).comp S.forward

private theorem backward_eval (u : σ → k) (a : P) :
    eval (point u) (S.backward a) = S.f (-u) a := by
  have e : (eval (point u)).comp (eval₂Hom C (fun i => -X i)) = eval (point (-u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,eval₂Hom_C,eval_C,eval_C]
    · intro i
      rw [RingHom.comp_apply,eval₂Hom_X',map_neg,eval_X,eval_X]
      simp [point]
  exact (DFunLike.congr_fun e (S.forward a)).trans (S.forward_eval (-u) a)

private theorem specialize (u : σ → k) (G : P →+* MvPolynomial σ P) (f : P →ₐ[k] P)
    (h : ∀ a, eval (point u) (G a) = f a) (p : MvPolynomial σ P) :
    eval (point u) (eval₂Hom G X p) = f (eval (point u) p) := by
  have he : (eval (point u)).comp (eval₂Hom G X) = f.toRingHom.comp (eval (point u)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,eval₂Hom_C,h,RingHom.comp_apply,eval_C]
      rfl
    · intro i
      rw [RingHom.comp_apply,eval₂Hom_X',eval_X,RingHom.comp_apply,eval_X]
      exact (f.commutes _).symm
  exact DFunLike.congr_fun he p

def transport : Transport y where
  fwd := S.forward
  rev := S.backward
  shift i := by
    apply grid
    intro u
    rw [forward_eval,S.shift,map_add,eval_C,eval_X]
    rfl
  unshift i := by
    apply grid
    intro u
    rw [backward_eval,S.shift,map_sub,eval_C,eval_X,Pi.neg_apply,map_neg,sub_eq_add_neg]
    rfl
  cancel₁ a := by
    apply grid
    intro u
    rw [specialize u S.backward _ (S.backward_eval u),forward_eval,S.cancel,eval_C]
  cancel₂ a := by
    apply grid
    intro u
    rw [specialize u S.forward _ (S.forward_eval u),backward_eval,eval_C]
    simpa only [neg_neg] using S.cancel (-u) a

theorem coordinates {B : Subalgebra k ℂ} (S : PointShifts y)
    (he : (P.val.comp (present k tau y)).range = B) :
    ∃ Q : Coordinates B σ, Q.y = y := by
  refine ⟨⟨y,S.transport,?_,?_,he⟩,rfl⟩
  · intro c
    apply grid
    intro u
    change eval (point u) (S.backward _) = _
    rw [backward_eval,AlgHom.commutes,eval_C]
  · apply grid
    intro u
    change eval (point u) (S.backward _) = _
    rw [backward_eval,S.fixed,eval_C]

end PointShifts
end
end PeriodFactor.Numbers
