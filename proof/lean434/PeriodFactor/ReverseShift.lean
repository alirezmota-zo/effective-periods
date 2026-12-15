import PeriodFactor.Derivation
import PeriodFactor.PointShifts

/-!
# Algebraic point shifts from a polynomial splitting

On the split polynomial ring, translate the variables while fixing the
coefficient ring. This gives an additive family even if the original
transport lacks an addition law. In particular the derivation of a pencil
need not be a sum of commuting derivations.
-/

noncomputable section
namespace PeriodFactor
open Numbers MvPolynomial

variable {σ : Type} {y : σ → P}

namespace Transport
variable (T : Transport y)

/-- Evaluate in the split coordinates after translating them by `u`. -/
def translateAt (u : σ → k) : P →+* P :=
  (eval₂Hom T.base.subtype (fun i => y i + algebraMap k P (u i))).comp T.encode

theorem translateAt_base (u : σ → k) (b : T.base) :
    T.translateAt u b = b := by
  rw [translateAt, RingHom.comp_apply, T.encode_base, eval₂Hom_C]
  rfl

theorem translateAt_fixed (u : σ → k) {a : P} (ha : T.rev a = C a) :
    T.translateAt u a = a :=
  T.translateAt_base u ⟨a, T.mem_base_of_fixed ha⟩

theorem translateAt_y (u : σ → k) (i : σ) :
    T.translateAt u (y i) = y i + algebraMap k P (u i) := by
  rw [translateAt, RingHom.comp_apply, T.encode_y, eval₂Hom_X']

theorem translateAt_zero (a : P) : T.translateAt 0 a = a := by
  simpa only [translateAt, Pi.zero_apply, map_zero, add_zero,
    RingHom.comp_apply, decode] using T.decode_encode a

variable (hs : ∀ c : k, T.rev (algebraMap k P c) = C (algebraMap k P c))

include hs in
theorem translateAt_add (u v : σ → k) (a : P) :
    T.translateAt u (T.translateAt v a) = T.translateAt (u + v) a := by
  have e : ((T.translateAt u).comp (T.translateAt v)).comp T.decode =
      (T.translateAt (u + v)).comp T.decode := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, T.decode_C, T.translateAt_base]
    · intro i
      simp only [RingHom.comp_apply, T.decode_X, T.translateAt_y, map_add,
        T.translateAt_fixed u (hs (v i)), Pi.add_apply, add_assoc]
  have h := DFunLike.congr_fun e (T.encode a)
  rwa [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, T.decode_encode] at h

theorem translateAt_poly (a : P) :
    ∃ p : MvPolynomial σ P, ∀ u : σ → k,
      eval (fun i => algebraMap k P (u i)) p = T.translateAt u a := by
  let F : MvPolynomial σ T.base →+* MvPolynomial σ P :=
    eval₂Hom (C.comp T.base.subtype) (fun i => C (y i) + X i)
  refine ⟨F (T.encode a), fun u => ?_⟩
  have e : (eval (fun i => algebraMap k P (u i))).comp F =
      eval₂Hom T.base.subtype (fun i => y i + algebraMap k P (u i)) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [F, RingHom.comp_apply, eval₂Hom_C, eval_C]
    · intro i
      simp only [F, RingHom.comp_apply, eval₂Hom_X', map_add, eval_C, eval_X]
  exact DFunLike.congr_fun e (T.encode a)

/-- Turn any transport fixing the scalars and Tate period into point shifts. -/
def pointShifts (hs : ∀ c : k, T.rev (algebraMap k P c) = C (algebraMap k P c))
    (ht : T.rev tau = C tau) : PointShifts y where
  f u := { T.translateAt u with commutes' := fun c => T.translateAt_fixed u (hs c) }
  fixed u := T.translateAt_fixed u ht
  shift u := T.translateAt_y u
  cancel u a := by
    change T.translateAt (-u) (T.translateAt u a) = a
    rw [T.translateAt_add hs, neg_add_cancel, T.translateAt_zero]
  poly := T.translateAt_poly

end Transport

/-- No commutation or parameter-linearity hypothesis on the pencil is needed. -/
def Pencil.pointShifts (p : Pencil y tau) : PointShifts y :=
  p.transport.pointShifts (fun c => p.fixed c) p.fixed_tau

end PeriodFactor
