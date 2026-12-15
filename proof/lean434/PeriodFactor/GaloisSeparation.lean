import PeriodFactor.Automorphism
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Separation by automorphisms over the rationals

Every automorphism of the algebraic numbers extends after fixing a
transcendence basis. Thus the common fixed field in ℂ is ℚ. Normalizing a
putative relation on conjugate columns at a nonzero coefficient and taking
differences with its transforms reduces the support. This proves independence
over ℂ, including the constant column when the original family includes 1.
-/

noncomputable section
namespace PeriodFactor.Numbers

/-- Extend an automorphism while fixing a transcendence basis. -/
theorem extend_algebraic_aut (τ : k ≃ₐ[ℚ] k) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : k, σ (x : ℂ) = (τ x : ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k ℂ
  let R := Algebra.adjoin k (Set.range ((↑) : s → ℂ))
  letI : IsAlgClosure R ℂ :=
    { isAlgClosed := inferInstance
      isAlgebraic := hs.isAlgebraic }
  let e : MvPolynomial s k ≃ₐ[k] R := hs.1.aevalEquiv
  let d := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s τ.toRingEquiv).trans e.toRingEquiv)
  let σ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ d
  have hσ (q : ℚ) : σ (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := by simp
  refine ⟨AlgEquiv.ofRingEquiv hσ,fun x => ?_⟩
  have h (a : k) : d (algebraMap k R a) = algebraMap k R (τ a) := by
    change e ((MvPolynomial.mapEquiv s τ.toRingEquiv) (e.symm (algebraMap k R a))) = _
    rw [e.symm.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C]
    exact e.commutes (τ a)
  change σ (algebraMap k ℂ x) = algebraMap k ℂ (τ x)
  rw [IsScalarTower.algebraMap_apply k R ℂ,IsScalarTower.algebraMap_apply k R ℂ,
    show σ (algebraMap R ℂ _) = _ from
      IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ d (algebraMap k R x),h]

theorem rational_of_aut_fixed {z : ℂ} (hz : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = z) :
    ∃ q : ℚ, algebraMap ℚ ℂ q = z := by
  obtain ⟨a,rfl⟩ := scalar_of_aut_fixed (fun σ => hz (σ.restrictScalars ℚ))
  have ha : a ∈ Set.range (algebraMap ℚ k) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr
    intro τ
    obtain ⟨σ,hσ⟩ := extend_algebraic_aut τ
    exact Subtype.ext ((hσ a).symm.trans (hz σ))
  obtain ⟨q,rfl⟩ := ha
  exact ⟨q,IsScalarTower.algebraMap_apply ℚ k ℂ q⟩

variable {J : Type*}

private theorem aut_relation {x : J → ℂ} (h : LinearIndependent ℚ x)
    (s : Finset J) (b : J → ℂ)
    (hb : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∑ j ∈ s, b j * σ (x j) = 0) :
    ∀ j ∈ s, b j = 0 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert j s hj ih =>
    by_cases hz : b j = 0
    · have e (σ : ℂ ≃ₐ[ℚ] ℂ) : ∑ i ∈ s, b i * σ (x i) = 0 := by
        simpa [Finset.sum_insert hj,hz] using hb σ
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hz
      · exact ih b e i hi
    let d (i : J) := b i / b j
    have hd : d j = 1 := div_self hz
    have e (σ : ℂ ≃ₐ[ℚ] ℂ) : ∑ i ∈ insert j s, d i * σ (x i) = 0 := by
      simp only [d, div_mul_eq_mul_div, ← Finset.sum_div, hb σ, zero_div]
    have fixed (i) (hi : i ∈ insert j s) (τ : ℂ ≃ₐ[ℚ] ℂ) : τ (d i) = d i := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hd,map_one]
      apply sub_eq_zero.mp
      refine ih (fun l => τ (d l) - d l) ?_ i hi
      intro σ
      have et := congrArg τ (e (σ.trans τ.symm))
      simp only [map_sum,map_mul,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply,map_zero] at et
      have hsub := congrArg₂ (· - ·) et (e σ)
      rw [← Finset.sum_sub_distrib, sub_zero] at hsub
      simpa only [← sub_mul,Finset.sum_insert hj,hd,map_one,sub_self,zero_mul,zero_add]
        using hsub
    have rat (i : J) : ∃ q : ℚ, i ∈ insert j s → algebraMap ℚ ℂ q = d i := by
      by_cases hi : i ∈ insert j s
      · obtain ⟨q,hq⟩ := rational_of_aut_fixed (fixed i hi)
        exact ⟨q,fun _ => hq⟩
      · exact ⟨0,fun h' => (hi h').elim⟩
    choose q hq using rat
    have hl : ∑ i ∈ insert j s, q i • x i = 0 := by
      refine (Finset.sum_congr rfl ?_).trans (e (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ))
      intro i hi
      rw [Algebra.smul_def,hq i hi]
      rfl
    have he := hq j (Finset.mem_insert_self _ _)
    rw [linearIndependent_iff'.mp h _ _ hl j (Finset.mem_insert_self _ _),map_zero,hd] at he
    exact (zero_ne_one he).elim

theorem galois_separation (x : J → ℂ) (h : LinearIndependent ℚ x) :
    LinearIndependent ℂ (fun j => fun σ : ℂ ≃ₐ[ℚ] ℂ => σ (x j)) := by
  apply linearIndependent_iff'.mpr
  intro s b hb
  apply aut_relation h s b
  intro σ
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hb σ

theorem varying (x : J → ℂ) (h : LinearIndependent ℚ (fun j : Option J => j.elim (1:ℂ) x))
    (c : J →₀ k) (hc : ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
      ∑ j ∈ c.support, (c j : ℂ) * σ (x j) = ∑ j ∈ c.support, (c j : ℂ) * x j) : c = 0 := by
  let b (i : Option J) : ℂ :=
    i.elim (-(∑ j ∈ c.support, (c j : ℂ) * x j)) (fun j => (c j : ℂ))
  have hz := aut_relation h (Finset.insertNone c.support) b (fun σ => by
    rw [Finset.sum_insertNone]
    change (-(∑ j ∈ c.support, (c j : ℂ) * x j)) * σ 1 +
      ∑ j ∈ c.support, (c j : ℂ) * σ (x j) = 0
    rw [map_one,mul_one,hc σ,neg_add_cancel])
  apply Finsupp.ext
  intro j
  by_cases hj : j ∈ c.support
  · exact Subtype.ext (hz (some j) (by simpa using hj))
  · exact Finsupp.notMem_support_iff.mp hj

end PeriodFactor.Numbers
