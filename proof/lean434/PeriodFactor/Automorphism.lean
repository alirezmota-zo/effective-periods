import PeriodFactor.Orbit
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Separation by actual field automorphisms

Over the field of algebraic numbers, automorphisms of the complex numbers
separate every tensor in the tensor square of the *numerical* period algebra.
Thus one may compare polynomial-curve paths with field automorphisms on finite
sets of periods. This does not assert that the paths realize those automorphisms.
-/

noncomputable section
namespace PeriodFactor.CM
open MvPolynomial TensorProduct

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private def translateVars (K ι : Type*) [Field K] : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (aeval (fun i => X i + 1)) (aeval (fun i => X i - 1))
    (by ext i; simp) (by ext i; simp)

/-- Extend simultaneous translation of a transcendence basis to the algebraic closure. -/
theorem move_transcendental [IsAlgClosed L] {z : L} (hz : Transcendental K z) :
    ∃ f : L ≃ₐ[K] L, f z = z + 1 := by
  have hi : AlgebraicIndepOn K id ({z} : Set L) := by
    apply (algebraicIndependent_singleton_iff (⟨z,rfl⟩ : ({z} : Set L))).mpr
    exact hz
  obtain ⟨s,hs,ht⟩ := exists_isTranscendenceBasis_superset hi
  let i : s := ⟨z,hs rfl⟩
  let R := Algebra.adjoin K (Set.range ((↑) : s → L))
  letI : IsAlgClosure R L :=
    { isAlgClosed := inferInstance
      isAlgebraic := ht.isAlgebraic }
  let e : MvPolynomial s K ≃ₐ[K] R := ht.1.aevalEquiv
  let d : R ≃ₐ[K] R := e.symm.trans ((translateVars K s).trans e)
  let σ : L ≃+* L := IsAlgClosure.equivOfEquiv L L d.toRingEquiv
  have hd (u : R) : σ (algebraMap R L u) = algebraMap R L (d u) :=
    IsAlgClosure.equivOfEquiv_algebraMap L L d.toRingEquiv u
  have hσ (u : K) : σ (algebraMap K L u) = algebraMap K L u := by
    rw [IsScalarTower.algebraMap_apply K R L u,hd,d.commutes]
  refine ⟨AlgEquiv.ofRingEquiv hσ,?_⟩
  have he : algebraMap R L (e (X i)) = z := by
    exact (ht.1.algebraMap_aevalEquiv _).trans (aeval_X _ _)
  have hdX : d (e (X i)) = e (X i) + 1 := by
    have h : translateVars K s (X i) = X i + 1 := aeval_X _ _
    simp only [d,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,h,map_add,map_one]
  rw [AlgEquiv.ofRingEquiv_apply,← he,hd,hdX,map_add,map_one]

end PeriodFactor.CM

namespace PeriodFactor.Numbers
open CM TensorProduct

theorem scalar_of_aut_fixed {z : ℂ} (h : ∀ σ : ℂ ≃ₐ[k] ℂ, σ z = z) :
    ∃ c : k, algebraMap k ℂ c = z := by
  have ha : IsAlgebraic k z := by
    by_contra ht
    obtain ⟨σ,hσ⟩ := move_transcendental (show Transcendental k z from ht)
    exact one_ne_zero (add_left_cancel ((hσ.symm.trans (h σ)).trans (add_zero z).symm))
  have hi : IsIntegral ℚ z := isIntegral_trans _ ha.isIntegral
  exact ⟨⟨z,mem_algebraicClosure_iff.mpr hi.isAlgebraic⟩,rfl⟩

/-- Extend linear independence over k to independence of the columns of
the automorphism evaluation matrix over ℂ. -/
theorem aut_columns {ι : Type*} {v : ι → ℂ} (hv : LinearIndependent k v)
    (s : Finset ι) (b : ι → ℂ)
    (h : ∀ σ : ℂ ≃ₐ[k] ℂ, ∑ i ∈ s, v i * σ (b i) = 0) :
    ∀ i ∈ s, b i = 0 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert j s hj ih =>
    by_cases hb : b j = 0
    · have h' : ∀ σ : ℂ ≃ₐ[k] ℂ, ∑ i ∈ s, v i * σ (b i) = 0 := by
        intro σ
        simpa only [Finset.sum_insert hj,hb,map_zero,mul_zero,zero_add] using h σ
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hb
      · exact ih b h' i hi
    let c := fun i => b i / b j
    have hc : c j = 1 := div_self hb
    have hc' (σ : ℂ ≃ₐ[k] ℂ) : ∑ i ∈ insert j s, v i * σ (c i) = 0 := by
      simp only [c,map_div₀,← mul_div_assoc,← Finset.sum_div,h σ,zero_div]
    have fix (i : ι) (hi : i ∈ insert j s) (τ : ℂ ≃ₐ[k] ℂ) : τ (c i) = c i := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hc,map_one]
      apply sub_eq_zero.mp
      refine ih (fun i => τ (c i) - c i) ?_ i hi
      intro σ
      have hx : ∑ i ∈ insert j s, v i * σ (τ (c i) - c i) = 0 := by
        simp only [map_sub,mul_sub,Finset.sum_sub_distrib,
          ← AlgEquiv.trans_apply,hc' (τ.trans σ),hc' σ,sub_zero]
      simpa only [Finset.sum_insert hj,hc,map_one,sub_self,map_zero,mul_zero,zero_add] using hx
    have alg (i : ι) : ∃ u : k, i ∈ insert j s → algebraMap k ℂ u = c i := by
      by_cases hi : i ∈ insert j s
      · obtain ⟨u,hu⟩ := scalar_of_aut_fixed (fix i hi)
        exact ⟨u,fun _ => hu⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    choose u hu using alg
    have hl : ∑ i ∈ insert j s, u i • v i = 0 := by
      refine (Finset.sum_congr rfl ?_).trans (hc' (AlgEquiv.refl : ℂ ≃ₐ[k] ℂ))
      intro i hi
      rw [Algebra.smul_def,hu i hi,mul_comm]
      rfl
    have he := hu j (Finset.mem_insert_self _ _)
    rw [linearIndependent_iff'.mp hv _ _ hl j (Finset.mem_insert_self _ _),map_zero,hc] at he
    exact (zero_ne_one he).elim

section
variable {A : Type*} [CommRing A] [Algebra k A] (j : A →ₐ[k] ℂ)
  (hj : Function.Injective j)

/- The embedding and its conjugates separate all tensors. -/
include hj in
theorem aut_tensor_separation_aux (z : A ⊗[k] A)
    (h : ∀ σ : ℂ ≃ₐ[k] ℂ, Algebra.TensorProduct.lift j (σ.toAlgHom.comp j)
      (fun _ _ => Commute.all _ _) z = 0) : z = 0 := by
  classical
  let e := Module.Free.chooseBasis k A
  let E := equivFinsuppOfBasisLeft (N := A) e
  obtain ⟨b,rfl⟩ := E.symm.surjective z
  have he : LinearIndependent k (fun i => j (e i)) :=
    e.linearIndependent.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr hj)
  have hz : ∀ i ∈ b.support, j (b i) = 0 := by
    apply aut_columns he b.support (fun i => j (b i))
    intro σ
    specialize h σ
    rw [show E.symm b = _ from equivFinsuppOfBasisLeft_symm_apply e b,Finsupp.sum,map_sum] at h
    simp only [Algebra.TensorProduct.lift_tmul] at h
    exact h
  have hb : b = 0 := by
    apply Finsupp.ext
    intro i
    by_cases hi : i ∈ b.support
    · exact (map_eq_zero_iff j hj).mp (hz i hi)
    · exact Finsupp.notMem_support_iff.mp hi
  rw [hb,map_zero]

include hj in
theorem orbitDense_of_finite_realization_aux {I D X : Type*} [CommRing D] {ι : A →+* D}
    {U : I → A →+* Polynomial A} {T : X → A →+* Polynomial D}
    (h : ∀ (σ : ℂ ≃ₐ[k] ℂ) (s : Finset A), ∃ g, Reach j ι U T g ∧
      ∀ a ∈ s, g a = σ (j a)) : OrbitDense j ι U T := by
  classical
  intro z hz
  apply aut_tensor_separation_aux j hj
  intro σ
  let e := Module.Free.chooseBasis k A
  let E := equivFinsuppOfBasisLeft (N := A) e
  obtain ⟨b,rfl⟩ := E.symm.surjective z
  obtain ⟨g,hg,he⟩ := h σ (b.support.image b)
  specialize hz g hg
  rw [show E.symm b = _ from equivFinsuppOfBasisLeft_symm_apply e b,Finsupp.sum,map_sum] at hz ⊢
  refine (Finset.sum_congr rfl ?_).trans hz
  intro i hi
  rw [Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul,
      he _ (Finset.mem_image_of_mem _ hi)]
  rfl

end

/-- The numerical inclusion and its conjugates separate all tensors. -/
theorem aut_tensor_separation (z : P ⊗[k] P)
    (h : ∀ σ : ℂ ≃ₐ[k] ℂ, Algebra.TensorProduct.lift P.val (σ.toAlgHom.comp P.val)
      (fun _ _ => Commute.all _ _) z = 0) : z = 0 :=
  aut_tensor_separation_aux P.val Subtype.val_injective z h

/-- Realizing each automorphism on each finite list separately suffices.
No compatibility among the paths for different lists is required. -/
theorem orbitDense_of_finite_realization {D I : Type} [CommRing D] {ι : P →+* D}
    {U : I → P →+* Polynomial P} {T : Galois.Γ → P →+* Polynomial D}
    (h : ∀ (σ : ℂ ≃ₐ[k] ℂ) (s : Finset P), ∃ g, Reach P.val ι U T g ∧
      ∀ a ∈ s, g a = σ a) : OrbitDense P.val ι U T :=
  orbitDense_of_finite_realization_aux P.val Subtype.val_injective h

/-- It is enough to approximate just two entries at a time. The approximating
paths need not send either entry to its desired value exactly. -/
theorem ratioTest_of_pair_approximation {D I : Type} [CommRing D] {ι : P →+* D}
    {U : I → P →+* Polynomial P} {T : Galois.Γ → P →+* Polynomial D}
    (h : ∀ (σ : ℂ ≃ₐ[k] ℂ) (a b : P), (σ a, σ b) ∈
      closure {p : ℂ × ℂ | ∃ g, Reach P.val ι U T g ∧ (g a, g b) = p}) :
    RatioTest k ι U T := by
  intro a b _ hb hu ht
  have hb' : (b : ℂ) ≠ 0 := (map_ne_zero_iff P.val Subtype.val_injective).mpr hb
  have fixed (σ : ℂ ≃ₐ[k] ℂ) : σ ((a : ℂ) / b) = (a : ℂ) / b := by
    rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff σ σ.injective).mpr hb') hb',
      mul_comm (σ (a : ℂ))]
    have hc : IsClosed {p : ℂ × ℂ | (b : ℂ) * p.1 = (a : ℂ) * p.2} :=
      isClosed_eq (continuous_const.mul continuous_fst) (continuous_const.mul continuous_snd)
    refine closure_minimal ?_ hc (h σ a b)
    rintro _ ⟨g,hg,rfl⟩
    exact (hg.cross hb hu ht).symm
  obtain ⟨u,hu⟩ := scalar_of_aut_fixed fixed
  exact ⟨u,Subtype.ext (div_eq_iff hb' |>.mp hu.symm)⟩

end PeriodFactor.Numbers
