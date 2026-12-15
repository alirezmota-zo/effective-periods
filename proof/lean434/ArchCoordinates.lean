import ArchAction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Selected coordinates give descent of both kernels and images for comparison
systems. Only equivariance under field automorphisms is used. -/
noncomputable section
namespace PeriodFactor.Numbers.Arch
open OAI.NumberTheory.Transcendence.Groups Matrix Module
set_option maxHeartbeats 1200000

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {F : Type} [Field F] [Algebra F ℂ] {S : Submodule ℂ (n → ℂ)}

omit [DecidableEq n] in
lemma frame (S : Submodule ℂ (n → ℂ)) {d : ℕ} (hd : finrank ℂ S = d) :
    ∃ (r : Fin d → n) (e : S ≃ₗ[ℂ] (Fin d → ℂ)), ∀ x j, e x j = x.val (r j) := by
  classical
  let l : n → Dual ℂ S := fun i => (LinearMap.proj i).comp S.subtype
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℂ l
  letI : Fintype κ := Fintype.ofInjective a ha
  have span : ⊤ ≤ Submodule.span ℂ (Set.range (l ∘ a)) := by
    rw [hs]
    intro f _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    have he : x = 0 := Subtype.ext (funext fun i => (Submodule.mem_iInf _).mp hx i)
    exact he ▸ Submodule.zero_mem _
  let b := Basis.mk hi span
  have hk : Fintype.card κ = d :=
    (finrank_eq_card_basis b).symm.trans (Subspace.dual_finrank_eq.trans hd)
  let t := (Fintype.equivFinOfCardEq hk).symm
  let u : S →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi (fun j => l (a (t j)))
  have hu : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hz : ⊤ ≤ LinearMap.ker (Dual.eval ℂ S x) := by
      apply span.trans
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨j,rfl⟩ := t.surjective i
      exact congrFun (LinearMap.mem_ker.mp hx) j
    exact Subtype.ext (funext fun i => hz (Submodule.mem_top (x := l i)))
  have hr : finrank ℂ S = finrank ℂ (Fin d → ℂ) := by rw [hd, finrank_pi, Fintype.card_fin]
  exact ⟨a ∘ t, LinearEquiv.ofBijective u ⟨hu,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hu⟩, fun _ _ => rfl⟩

omit [DecidableEq n] [Fintype n] in
lemma matrix_rat (f : (m → ℂ) →ₗ[ℂ] (n → ℂ))
    (hf : ∀ (σ : GalC), Fixes σ F → ∀ x, twist σ (f x) = f (twist σ x)) :
    IsRationalPoint F (LinearMap.toMatrix' f) := by
  intro σ hσ
  apply ext_iff_mulVec.mpr
  intro y
  obtain ⟨x,rfl⟩ := twist_surjective σ y
  rw [← twist_matrix_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hf σ hσ]

omit [DecidableEq n] in
lemma embed_frame (hs : DefinedOver F (SetLike.coe S)) {d : ℕ} (hd : finrank ℂ S = d) :
    ∃ (r : (n → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (f : (Fin d → ℂ) →ₗ[ℂ] (n → ℂ)),
      (∀ x, r (f x) = x) ∧ LinearMap.range f = S ∧
      (∀ σ : GalC, Fixes σ F → ∀ x, twist σ (f x) = f (twist σ x)) ∧
      (∀ σ : GalC, ∀ x, twist σ (r x) = r (twist σ x)) := by
  obtain ⟨a,e,he⟩ := frame S hd
  let r : (n → ℂ) →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi fun i => LinearMap.proj (a i)
  let f := S.subtype.comp e.symm.toLinearMap
  have hr (x : S) : r x.val = e x := funext fun j => (he x j).symm
  have hrf (x) : r (f x) = x := (hr (e.symm x)).trans (e.apply_symm_apply x)
  have rt (σ : GalC) (x) : twist σ (r x) = r (twist σ x) := rfl
  refine ⟨r, f, hrf, ?_, ?_, rt⟩
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.symm.surjective,
        Submodule.map_top, Submodule.range_subtype]
  · intro σ hσ x
    let y : S := ⟨twist σ (f x), hs σ hσ (e.symm x).property⟩
    have hy : e y = twist σ x := by
      rw [← hr]
      change r (twist σ (f x)) = _
      rw [← rt, hrf]
    exact congrArg Subtype.val (e.injective (hy.trans (e.apply_symm_apply _).symm))

omit [DecidableEq n] in
lemma mono_frame (hs : DefinedOver F (SetLike.coe S)) {d : ℕ} (hd : finrank ℂ S = d) :
    ∃ A : Matrix n (Fin d) ℂ, IsRationalPoint F A ∧ Function.Injective A.mulVec ∧
      A.mulVecLin.range = S := by
  obtain ⟨r,f,hr,he,hf,_⟩ := embed_frame hs hd
  refine ⟨_,matrix_rat f hf, ?_, ?_⟩
  · intro x y h
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
    exact (show Function.LeftInverse r f from hr).injective h
  · rw [show (LinearMap.toMatrix' f).mulVecLin = f from
      LinearMap.ext (fun x => LinearMap.toMatrix'_mulVec f x)]
    exact he

lemma epi_frame (hs : DefinedOver F (SetLike.coe S)) {d : ℕ}
    (hd : Fintype.card n - finrank ℂ S = d) :
    ∃ A : Matrix (Fin d) n ℂ, IsRationalPoint F A ∧ Function.Surjective A.mulVec ∧
      A.mulVecLin.ker = S := by
  obtain ⟨r,f,hr,he,hf,ht⟩ := embed_frame hs rfl
  let p := (LinearMap.id : Module.End ℂ (n → ℂ)) - f.comp r
  have hp (x) : p x = x - f (r x) := rfl
  have kp : p.ker = S := by
    rw [← he]
    ext x
    rw [LinearMap.mem_ker, hp, sub_eq_zero]
    constructor
    · exact fun h => ⟨_,h.symm⟩
    · rintro ⟨y,rfl⟩
      rw [hr]
  have dp : finrank ℂ p.range = d := by
    have h := p.finrank_range_add_finrank_ker
    rw [kp, finrank_pi] at h
    omega
  obtain ⟨a,e,ha⟩ := frame p.range dp
  let q := e.toLinearMap.comp p.rangeRestrict
  have hq (x j) : q x j = p x (a j) := ha _ _
  refine ⟨_, matrix_rat q ?_, ?_, ?_⟩
  · intro σ hσ x
    have hpσ : twist σ (p x) = p (twist σ x) := by
      rw [hp, hp, twist_sub, hf σ hσ, ht]
    ext j
    rw [twist_pi_apply, hq, hq, ← hpσ, twist_pi_apply]
  · intro y
    obtain ⟨⟨_,x,rfl⟩,hy⟩ := e.surjective y
    exact ⟨x,(LinearMap.toMatrix'_mulVec _ _).trans hy⟩
  · ext x
    rw [← kp, LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec]
    change e (p.rangeRestrict x) = 0 ↔ p x = 0
    rw [map_eq_zero_iff _ e.injective]
    exact Subtype.ext_iff

end PeriodFactor.Numbers.Arch
