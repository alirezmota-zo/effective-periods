import PeriodFactor.Law
import PeriodFactor.Detection

/-!
# The coefficient tests furnished by the period presentation

After splitting off all the y variables, freeness of the coefficient algebra
over the distinguished polynomial line suffices. The variables and the scalar
action are those of `present`. The nontrivial splitting of τ is supplied by
the complementary CM types.
-/

noncomputable section
namespace PeriodFactor.Detection
open MvPolynomial

variable {A k σ Γ : Type*} [CommRing A] [IsDomain A] [Field k] [Algebra k A]
    {τ : A} [Nonempty Γ] {y : σ → A}

omit [IsDomain A] in
theorem presentation_compat (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (r : Poly σ k) :
    (T.algSplit hs).symm (present k τ y r) =
      map (Polynomial.aeval (R := k) (⟨τ,T.mem_base_of_fixed ht⟩ : T.coeffs hs)).toRingHom
        (optionEquivRight k σ r) := by
  let v : T.coeffs hs := ⟨τ,T.mem_base_of_fixed ht⟩
  have h : (T.algSplit hs).symm.toRingEquiv.toRingHom.comp (present k τ y).toRingHom =
      (map (Polynomial.aeval v).toRingHom).comp (optionEquivRight k σ).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (T.algSplit hs).symm (present k τ y (C c)) =
        map (Polynomial.aeval v).toRingHom (optionEquivRight k σ (C c))
      rw [optionEquivRight_C,map_C]
      change (T.algSplit hs).symm ((present k τ y) (algebraMap k (Poly σ k) c)) =
        C (Polynomial.aeval v (Polynomial.C c))
      rw [AlgHom.commutes,AlgEquiv.commutes,Polynomial.aeval_C]
      rfl
    · intro i
      change (T.algSplit hs).symm (present k τ y (X i)) =
        map (Polynomial.aeval v).toRingHom (optionEquivRight k σ (X i))
      cases i with
      | none =>
        rw [optionEquivRight_X_none,map_C,present_none]
        change (T.algSplit hs).symm τ = C (Polynomial.aeval v Polynomial.X)
        rw [Polynomial.aeval_X,AlgEquiv.symm_apply_eq]
        exact (T.decode_C v).symm
      | some j =>
        rw [optionEquivRight_X_some,map_X,present_some,AlgEquiv.symm_apply_eq,T.algSplit_X]
  exact DFunLike.congr_fun h r

theorem transport_split (S : CM.System τ Γ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ)
    (hfree : letI := (Polynomial.aeval (R := k) (⟨τ,T.mem_base_of_fixed ht⟩ : T.coeffs hs)).toRingHom.toAlgebra
             Module.Free (Polynomial k) (T.coeffs hs)) :
    ∃ x z, x * z = (present k τ y).toRingHom (X none) ∧
      Detected (present k τ y).toRingHom x ∧ Detected (present k τ y).toRingHom z := by
  letI := (Polynomial.aeval (R := k) (⟨τ,T.mem_base_of_fixed ht⟩ : T.coeffs hs)).toRingHom.toAlgebra
  haveI : Module.Free (Polynomial k) (T.coeffs hs) := hfree
  obtain ⟨x,z,hxz,hx,hz⟩ := S.split_tate
  have he : x*z = (present k τ y).toRingHom (X none) := hxz.symm.trans (present_none y).symm
  exact ⟨x,z,he,split (T.algSplit hs).symm.toRingEquiv (optionEquivRight k σ).toRingEquiv
    (present k τ y).toRingHom (presentation_compat T hs ht)
    (optionEquivRight_X_none k σ) Polynomial.irreducible_X he hx.not_isUnit hz.not_isUnit⟩

end PeriodFactor.Detection
