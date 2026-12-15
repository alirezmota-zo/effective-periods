import PeriodFactor.Graded

/-!
# The normalized map over an overring

The Tate period is invertible in V, but need not be invertible in A.
Normalization of a single polynomial curve uses only this one inverse.
The map into the tensor product is split after substituting the original
coordinates, with values in V. No linear projection V → A is required.
-/
namespace PeriodFactor.Curve
open MvPolynomial
open scoped TensorProduct
noncomputable section
variable {k A V σ : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing V] [Algebra k V]
    {τ : A} {y : σ → A}

def norm (k σ : Type*) [Field k] [Algebra k V] (v : V) :
    Polynomial V →+* V ⊗[k] Poly σ k :=
  Polynomial.eval₂RingHom
    (Algebra.TensorProduct.includeLeft : V →ₐ[k] V ⊗[k] Poly σ k).toRingHom
    (v ⊗ₜ[k] (X none : Poly σ k))

def back (j : A →ₐ[k] V) (τ : A) (y : σ → A) : V ⊗[k] Poly σ k →ₐ[k] V :=
  Algebra.TensorProduct.lift (AlgHom.id k V) (j.comp (present k τ y))
    (fun _ _ => Commute.all _ _)

theorem norm_const (k σ : Type*) [Field k] [Algebra k V] (v z : V) :
    norm k σ v (Polynomial.C z) = z ⊗ₜ[k] (1 : Poly σ k) := by
  simp only [norm,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
  rfl

theorem back_tmul (j : A →ₐ[k] V) (z : V) (p : Poly σ k) :
    back j τ y (z ⊗ₜ[k] p) = z * j (present k τ y p) := by
  rw [back,Algebra.TensorProduct.lift_tmul]
  rfl

theorem norm_back (j : A →ₐ[k] V) {v : V} (hv : v * j τ = 1) (p : Polynomial V) :
    back j τ y (norm k σ v p) = p.eval 1 := by
  have h : (back j τ y).toRingHom.comp (norm k σ v) = Polynomial.evalRingHom (1 : V) := by
    apply Polynomial.ringHom_ext
    · intro z
      change back j τ y (norm k σ v (Polynomial.C z)) = (Polynomial.C z).eval 1
      rw [norm_const,back_tmul,map_one,map_one,mul_one,Polynomial.eval_C]
    · change back j τ y (norm k σ v Polynomial.X) = Polynomial.eval 1 Polynomial.X
      rw [norm,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,back_tmul,present_none,hv,
        Polynomial.eval_X]
  exact DFunLike.congr_fun h p

variable (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (j : A →ₐ[k] V) (H : A →ₐ[k] Polynomial V)
    (v : V)

def raw : A →+* V ⊗[k] Poly σ k :=
  (eval₂Hom ((norm k σ v).comp (H.toRingHom.comp T.base.subtype))
    (fun i => 1 ⊗ₜ[k] (X (some i) : Poly σ k))).comp T.encode

theorem base (a : T.base) : raw T H v a = norm k σ v (H a) := by
  rw [raw,RingHom.comp_apply,T.encode_base,eval₂Hom_C]
  rfl

theorem coord (i : σ) : raw T H v (y i) = 1 ⊗ₜ[k] (X (some i) : Poly σ k) := by
  rw [raw,RingHom.comp_apply,T.encode_y,eval₂Hom_X']

def chart (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c)) :
    A →ₐ[k] V ⊗[k] Poly σ k where
  toRingHom := raw T H v
  commutes' := by
    intro c
    change raw T H v (algebraMap k A c) = _
    rw [base T H v ⟨_,T.mem_base_of_fixed (hs c)⟩]
    change norm k σ v (H (algebraMap k A c)) = _
    rw [H.commutes,Polynomial.algebraMap_apply,norm_const,Algebra.TensorProduct.algebraMap_apply]

include ht in
theorem chart_base (hv : v * j τ = 1)
    (hτ : H τ = Polynomial.C (j τ) * Polynomial.X) (p : Poly σ k) :
    chart T H v hs (present k τ y p) = 1 ⊗ₜ[k] p := by
  have e : (chart T H v hs).comp (present k τ y) =
      (Algebra.TensorProduct.includeRight : Poly σ k →ₐ[k] V ⊗[k] Poly σ k) := by
    ext i
    change raw T H v (present k τ y (X i)) = 1 ⊗ₜ[k] X i
    cases i with
    | none =>
      rw [present_none,base T H v ⟨_,T.mem_base_of_fixed ht⟩]
      change norm k σ v (H τ) = _
      rw [hτ,map_mul,norm_const,norm,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
          Algebra.TensorProduct.tmul_mul_tmul,mul_comm (j τ),hv,one_mul]
    | some i => rw [present_some,coord]
  exact DFunLike.congr_fun e p

theorem chart_back (hv : v * j τ = 1) (h1 : ∀ a, (H a).eval 1 = j a) (a : A) :
    back j τ y (chart T H v hs a) = j a := by
  rw [← T.decode_encode a]
  induction T.encode a using MvPolynomial.induction_on with
  | C r =>
    rw [T.decode_C]
    change back j τ y (raw T H v r) = _
    rw [base,norm_back j hv,h1]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,T.decode_X,map_mul,map_mul,map_mul,hp]
    change j _ * back j τ y (raw T H v (y i)) = _
    rw [coord,back_tmul,one_mul,present_some]

end
end PeriodFactor.Curve
