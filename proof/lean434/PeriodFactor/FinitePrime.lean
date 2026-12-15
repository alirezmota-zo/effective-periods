import PeriodFactor.FiniteChart
import PeriodFactor.ScaleOrbit

/-!
# Descent of prime ideals by weighted doubling on finite tuples

Apply a normalized chart only to the coefficients occurring in one
ideal membership witness. Different witnesses need no common scaling.
-/
noncomputable section
namespace PeriodFactor.Curve
open MvPolynomial LocalizedContraction
open scoped TensorProduct
variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]
    {τ : A} {y : σ → A}

private theorem prime_kernel {B D V : Type*} [CommRing B] [Algebra k B]
    [CommRing D] [Algebra k D] [CommRing V] [Algebra k V] [IsDomain V] [IsAlgClosed k]
    (J : Ideal B) [J.IsPrime] (G : D →ₐ[k] V ⊗[k] B) :
    (RingHom.ker ((TensorSection.reduce J).comp G).toRingHom).IsPrime := by
  haveI : IsDomain (V ⊗[k] (B ⧸ J)) := IdealTransfer.tensor_domain
  exact RingHom.ker_isPrime _

theorem prime_of_scales [IsDomain A] [CharZero A] [IsAlgClosed k]
    (h0 : τ ≠ 0) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (M : FiniteMotion.Scales k τ)
    (J : Ideal (Poly σ k)) (hJ : J.IsPrime)
    (sat : ∀ a, τ*a ∈ J.map (present k τ y).toRingHom → a ∈ J.map (present k τ y).toRingHom) :
    (J.map (present k τ y).toRingHom).IsPrime := by
  letI : IsDomain (Localization.Away τ) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  letI : IsDomain (Over k k τ) := IdealTransfer.tensor_domain
  letI : J.IsPrime := hJ
  let I := J.map (present k τ y).toRingHom
  let f := j k k τ
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv'.mp (unit_image k k τ)
  suffices step : ∀ a b, a*b ∈ I → (a ∈ I ∧ a ≠ 1) ∨ (b ∈ I ∧ b ≠ 1) by
    refine ⟨(Ideal.ne_top_iff_one I).mpr ?_,fun {x y} h => (step _ _ h).imp And.left And.left⟩
    intro h
    exact (step 1 1 (by rwa [one_mul])).elim (fun e => e.2 rfl) (fun e => e.2 rfl)
  intro a b hab
  obtain ⟨s,hs₀,hs₁⟩ := finite_ideal T hs ht J a b hab
  obtain ⟨S,hτ,H,hS,h1,h2⟩ := M.curves s
  let R := S ⊓ T.coeffs hs
  have hR : R ≤ T.coeffs hs := inf_le_right
  have hr : τ ∈ R := ⟨hτ,T.mem_base_of_fixed ht⟩
  obtain ⟨u,w,hu,hw,huw⟩ := hs₁ R hr (fun z hz => ⟨hS z hz,hs₀ z hz⟩) hR
  let inc : R →ₐ[k] S := Subalgebra.inclusion inf_le_left
  let H' := (Polynomial.mapAlgHom f).comp (H.comp inc)
  have ht' : H' ⟨τ,hr⟩ = Polynomial.C (f τ)*Polynomial.X := by
    change (H ⟨τ,hτ⟩).map f.toRingHom = _
    rw [h2,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
    rfl
  have he' (x : R) : (H' x).eval 1 = f x := by
    change ((H (inc x)).map f.toRingHom).eval 1 = _
    rw [← map_one f.toRingHom,Polynomial.eval_map_apply,h1]
    rfl
  obtain ⟨G,hG,hback⟩ := finite_chart R hr y f H' v hv ht' he'
  let L := (TensorSection.reduce J).comp G
  have hin : J.map (presentAt R hr σ).toRingHom ≤ RingHom.ker L.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change TensorSection.reduce J (G (presentAt R hr σ p)) = 0
    rw [hG,TensorSection.reduce_tmul,Ideal.Quotient.eq_zero_iff_mem.mpr hp,
      TensorProduct.tmul_zero]
  have hprime : (RingHom.ker L.toRingHom).IsPrime := prime_kernel J G
  have takeBack (x : MvPolynomial σ R) (hx : x ∈ RingHom.ker L.toRingHom) :
      decodeAt R y x ∈ I ∧ decodeAt R y x ≠ 1 := by
    constructor
    · apply contract k k _ sat
      rw [Ideal.map_map,← hback]
      exact TensorSection.lift_mem (AlgHom.id k _) (f.comp (present k τ y)) J (x := G x) hx
    · intro eq
      have ex : x = 1 := decodeAt_injective T hs R hR (eq.trans (map_one _).symm)
      exact (Ideal.ne_top_iff_one _).mp hprime.ne_top (ex ▸ hx)
  rw [← hu,← hw]
  exact (hprime.mem_or_mem (hin huw)).imp (takeBack u) (takeBack w)

end PeriodFactor.Curve

