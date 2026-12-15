import PeriodFactor.FiniteIdeal
import PeriodFactor.Away

/-!
# A normalized chart over a coefficient subalgebra

The polynomial path need only act on the chosen subalgebra of coefficients.
The polynomial variables are inserted independently. Substituting the
original coordinates then recovers the decoding map in the overring.
-/

noncomputable section
namespace PeriodFactor.Curve
open MvPolynomial
open scoped TensorProduct
variable {k A σ V : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing V] [Algebra k V] {τ : A}

theorem finite_chart (R : Subalgebra k A) (hτ : τ ∈ R) (y : σ → A)
    (j : A →ₐ[k] V) (H : R →ₐ[k] Polynomial V) (v : V)
    (hv : v * j τ = 1) (hT : H ⟨τ,hτ⟩ = Polynomial.C (j τ) * Polynomial.X)
    (h1 : ∀ a, (H a).eval 1 = j (a : A)) :
    ∃ G : MvPolynomial σ R →ₐ[k] V ⊗[k] Poly σ k,
      (∀ p, G (presentAt R hτ σ p) = 1 ⊗ₜ[k] p) ∧
      (∀ a, back j τ y (G a) = j (decodeAt R y a)) := by
  let φ := eval₂Hom ((norm k σ v).comp H.toRingHom)
    (fun i : σ => 1 ⊗ₜ[k] (X (some i) : Poly σ k))
  have hC (r : R) : φ (C r) = norm k σ v (H r) := by
    unfold φ
    rw [eval₂Hom_C]
    rfl
  have hX (i : σ) : φ (X i) = 1 ⊗ₜ[k] (X (some i) : Poly σ k) := eval₂Hom_X' _ _ _
  let G : MvPolynomial σ R →ₐ[k] V ⊗[k] Poly σ k := {
    toRingHom := φ
    commutes' := by
      intro c
      change φ (C (algebraMap k R c)) = _
      rw [hC,H.commutes,Polynomial.algebraMap_apply,norm_const,
        Algebra.TensorProduct.algebraMap_apply] }
  refine ⟨G,?_,?_⟩
  · have e : G.comp (presentAt R hτ σ) =
        (Algebra.TensorProduct.includeRight : Poly σ k →ₐ[k] V ⊗[k] Poly σ k) := by
      ext i
      change φ (present k (C (⟨τ,hτ⟩ : R)) X (X i)) = 1 ⊗ₜ[k] X i
      cases i with
      | none =>
        rw [present_none,hC,hT,map_mul,norm_const,norm,Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X,Algebra.TensorProduct.tmul_mul_tmul,mul_comm (j τ),hv,one_mul]
      | some i => rw [present_some,hX]
    exact fun p => DFunLike.congr_fun e p
  · have e : (back j τ y).toRingHom.comp φ = j.toRingHom.comp (decodeAt R y).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change back j τ y (φ (C r)) = j (eval₂Hom R.val.toRingHom y (C r))
        rw [hC,norm_back j hv,h1,eval₂Hom_C]
        rfl
      · intro i
        change back j τ y (φ (X i)) = j (eval₂Hom R.val.toRingHom y (X i))
        rw [hX,back_tmul,one_mul,present_some,eval₂Hom_X']
    exact fun a => DFunLike.congr_fun e a

end PeriodFactor.Curve
