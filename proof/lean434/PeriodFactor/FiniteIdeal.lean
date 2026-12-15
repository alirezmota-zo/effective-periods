import PeriodFactor.Primitive

/-!
# Ideal witnesses over finite sets of coefficients

After splitting the coordinates, a product and all the data witnessing
its membership in an extended ideal involve only finitely many elements
of the coefficient ring. The lifted identity holds over every intermediate
coefficient algebra containing these elements and the Tate parameter.
-/

noncomputable section
namespace PeriodFactor.Curve
open MvPolynomial

variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A] {τ : A} {y : σ → A}

def decodeAt (R : Subalgebra k A) (y : σ → A) : MvPolynomial σ R →ₐ[k] A where
  toRingHom := eval₂Hom R.val.toRingHom y
  commutes' := by
    intro c
    exact eval₂Hom_C _ _ (algebraMap k R c)

def presentAt (R : Subalgebra k A) (hτ : τ ∈ R) (σ : Type*) :
    Poly σ k →ₐ[k] MvPolynomial σ R :=
  present k (C (⟨τ,hτ⟩ : R)) X

theorem decodeAt_C (R : Subalgebra k A) (y : σ → A) (z : R) :
    decodeAt R y (C z) = (z : A) :=
  eval₂Hom_C _ _ _

theorem decodeAt_X (R : Subalgebra k A) (y : σ → A) (i : σ) :
    decodeAt R y (X i) = y i :=
  eval₂Hom_X' _ _ _

theorem decode_present (R : Subalgebra k A) (hτ : τ ∈ R) (y : σ → A) (p : Poly σ k) :
    decodeAt R y (presentAt R hτ σ p) = present k τ y p := by
  have he : (decodeAt R y).comp (presentAt R hτ σ) = present k τ y := by
    ext i
    rw [AlgHom.comp_apply,presentAt]
    cases i with
    | none => rw [present_none,present_none,decodeAt_C]
    | some i => rw [present_some,present_some,decodeAt_X]
  exact DFunLike.congr_fun he p

variable (T : Transport y)
  (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))

theorem decodeAt_injective (R : Subalgebra k A) (hR : R ≤ T.coeffs hs) :
    Function.Injective (decodeAt R y) := by
  let j := (Subalgebra.inclusion hR).toRingHom
  have h (p : MvPolynomial σ R) : (T.algSplit hs) (map j p) = decodeAt R y p :=
    eval₂Hom_map_hom j y (T.coeffs hs).val.toRingHom p
  intro p q he
  exact MvPolynomial.map_injective j (Subalgebra.inclusion_injective hR)
    ((T.algSplit hs).injective ((h p).trans (he.trans (h q).symm)))

theorem finite_decode (a : A) :
    ∃ s : Finset A, (∀ z ∈ s, z ∈ T.coeffs hs) ∧
      ∀ R : Subalgebra k A, (∀ z ∈ s, z ∈ R) →
        ∃ p : MvPolynomial σ R, decodeAt R y p = a := by
  classical
  rw [← T.decode_encode a]
  induction T.encode a using MvPolynomial.induction_on with
  | C r =>
    refine ⟨{r.val},?_,fun R hR => ⟨C (⟨r.val,hR _ (by simp)⟩ : R),?_⟩⟩
    · intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact r.property
    · rw [decodeAt_C,T.decode_C]
  | add p q hp hq =>
    obtain ⟨s,hs₁,hs₂⟩ := hp
    obtain ⟨t,ht₁,ht₂⟩ := hq
    refine ⟨s ∪ t,fun z hz => (Finset.mem_union.mp hz).elim (hs₁ z) (ht₁ z), fun R hR => ?_⟩
    obtain ⟨a,ha⟩ := hs₂ R (fun z hz => hR z (Finset.mem_union_left _ hz))
    obtain ⟨b,hb⟩ := ht₂ R (fun z hz => hR z (Finset.mem_union_right _ hz))
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨s,hs₁,hs₂⟩ := hp
    refine ⟨s,hs₁,fun R hR => ?_⟩
    obtain ⟨a,ha⟩ := hs₂ R hR
    exact ⟨a * X i,by rw [map_mul,ha,decodeAt_X,map_mul,T.decode_X]⟩

theorem finite_member (J : Ideal (Poly σ k)) {a : A}
    (ha : a ∈ J.map (present k τ y).toRingHom) :
    ∃ s : Finset A, (∀ z ∈ s, z ∈ T.coeffs hs) ∧
      ∀ R : Subalgebra k A, ∀ hτ : τ ∈ R, (∀ z ∈ s, z ∈ R) →
        ∃ p : MvPolynomial σ R, decodeAt R y p = a ∧ p ∈ J.map (presentAt R hτ σ).toRingHom := by
  classical
  unfold Ideal.map Ideal.span at ha
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    exact ⟨∅,by simp,fun R hτ _ => ⟨presentAt R hτ σ p,decode_present R hτ y p,
      Ideal.mem_map_of_mem _ hp⟩⟩
  | zero => exact ⟨∅,by simp,fun R hτ _ => ⟨0,map_zero _,Ideal.zero_mem _⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨s,hs₁,hs₂⟩ := ha
    obtain ⟨t,ht₁,ht₂⟩ := hb
    refine ⟨s ∪ t,fun z hz => (Finset.mem_union.mp hz).elim (hs₁ z) (ht₁ z),
      fun R hτ hR => ?_⟩
    obtain ⟨p,hp,hp'⟩ := hs₂ R hτ (fun z hz => hR z (Finset.mem_union_left _ hz))
    obtain ⟨q,hq,hq'⟩ := ht₂ R hτ (fun z hz => hR z (Finset.mem_union_right _ hz))
    exact ⟨p+q,by rw [map_add,hp,hq],Ideal.add_mem _ hp' hq'⟩
  | smul c a _ ha =>
    obtain ⟨s,hs₁,hs₂⟩ := ha
    obtain ⟨t,ht₁,ht₂⟩ := finite_decode T hs c
    refine ⟨s ∪ t,fun z hz => (Finset.mem_union.mp hz).elim (hs₁ z) (ht₁ z),
      fun R hτ hR => ?_⟩
    obtain ⟨p,hp,hp'⟩ := hs₂ R hτ (fun z hz => hR z (Finset.mem_union_left _ hz))
    obtain ⟨q,hq⟩ := ht₂ R (fun z hz => hR z (Finset.mem_union_right _ hz))
    exact ⟨q*p,by rw [map_mul,hp,hq,smul_eq_mul],Ideal.mul_mem_left _ _ hp'⟩

/-- Both factors and the ideal certificate are available simultaneously.
The injectivity of the decoding map identifies the lifted product with
the independently lifted ideal certificate. -/
theorem finite_ideal (ht : T.rev τ = C τ) (J : Ideal (Poly σ k)) (a b : A)
    (hab : a*b ∈ J.map (present k τ y).toRingHom) :
    ∃ s : Finset A, (∀ z ∈ s, z ∈ T.coeffs hs) ∧
      ∀ R : Subalgebra k A, ∀ hτ : τ ∈ R, (∀ z ∈ s, z ∈ R) → R ≤ T.coeffs hs →
        ∃ u v : MvPolynomial σ R, decodeAt R y u = a ∧ decodeAt R y v = b ∧
          u*v ∈ J.map (presentAt R hτ σ).toRingHom := by
  classical
  obtain ⟨s,hs₁,hs₂⟩ := finite_decode T hs a
  obtain ⟨t,ht₁,ht₂⟩ := finite_decode T hs b
  obtain ⟨w,hw₁,hw₂⟩ := finite_member T hs J hab
  refine ⟨insert τ (s ∪ t ∪ w),?_,fun R hτ hR hsub => ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact T.mem_base_of_fixed ht
    rcases Finset.mem_union.mp hz with hz|hz
    · exact (Finset.mem_union.mp hz).elim (hs₁ z) (ht₁ z)
    · exact hw₁ _ hz
  · obtain ⟨u,hu⟩ := hs₂ R (fun z hz => hR z (by simp [hz]))
    obtain ⟨v,hv⟩ := ht₂ R (fun z hz => hR z (by simp [hz]))
    obtain ⟨p,hp,hp'⟩ := hw₂ R hτ (fun z hz => hR z (by simp [hz]))
    have he : u*v = p := decodeAt_injective T hs R hsub (by rw [map_mul,hu,hv,hp])
    exact ⟨u,v,hu,hv,he.symm ▸ hp'⟩

end PeriodFactor.Curve
