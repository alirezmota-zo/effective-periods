import PeriodFactor.Galois
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Reducing finite arithmetic labels to CM labels

Start with any finite set of algebraic inputs, with no condition on complex
conjugation. For each conjugate of complex conjugation assume that the
paired sum of labels is constant. The constants agree by minimality of a
single label. The right stabilizer of the label then contains the required
commutators. The coefficients of the orbit polynomial of one primitive
element give finitely many tests commuting with conjugation.
-/

noncomputable section
namespace PeriodFactor.Numbers.Galois
open ComplexConjugate Polynomial

abbrev AutK := k ≃ₐ[ℚ] k

def embed (g : AutK) : Γ := inclusion.comp g.toAlgHom

def liftΓ (γ : Γ) : AutK :=
  let f : k →ₐ[ℚ] k := γ.codRestrict (algebraicClosure ℚ ℂ).toSubalgebra
    (fun x => mem_algebraicClosure_iff.mpr
      (IsAlgebraic.algHom γ (Algebra.IsAlgebraic.isAlgebraic x)))
  AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)

@[simp] theorem embed_lift (γ : Γ) : embed (liftΓ γ) = γ :=
  AlgHom.ext fun _ => rfl

def conjK : AutK := liftΓ (c inclusion)

theorem conjK_apply (z : k) : conjK z = bar z := rfl

theorem conjK_embed (g : AutK) : embed (conjK * g) = c (embed g) :=
  AlgHom.ext fun _ => rfl

theorem embed_apply (g : AutK) (z : k) : embed g z = inclusion (g z) := rfl

/-- Finite arithmetic tests, with no real or CM field restriction. -/
def FiniteInputs (n : Γ → ℕ) : Prop :=
  ∃ s : Finset k, ∀ γ δ : Γ, (∀ z ∈ s, γ z = δ z) → n γ = n δ

/-- A constant for every conjugate of complex conjugation.
A priori these constants are allowed to vary with g. -/
def AllPairs (n : Γ → ℕ) : Prop :=
  ∀ g : AutK, ∃ w : ℕ, ∀ h : AutK, n (embed (g*h)) + n (embed (g*conjK*h)) = w

def UniformPairs (n : Γ → ℕ) (w : ℕ) : Prop :=
  ∀ g h : AutK, n (embed (g*h)) + n (embed (g*conjK*h)) = w

variable {n : Γ → ℕ} {w : ℕ}

/-- A single primitive element suffices, even before imposing the pairing. -/
theorem FiniteInputs.single (hn : FiniteInputs n) :
    ∃ α : k, ∀ γ δ : Γ, γ α = δ α → n γ = n δ := by
  obtain ⟨s,hs⟩ := hn
  let K := IntermediateField.adjoin ℚ (s : Set k)
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨u,hu⟩ := Field.exists_primitive_element ℚ K
  refine ⟨K.val u, fun γ δ h => hs γ δ ?_⟩
  have he : γ.comp K.val = δ.comp K.val :=
    (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ
      (fun _ => IsAlgClosed.splits _) u (γ.comp K.val)).mp hu (δ.comp K.val) h
  intro x hx
  exact DFunLike.congr_fun he ⟨x, IntermediateField.subset_adjoin ℚ (s : Set k) hx⟩

theorem AllPairs.uniform (h : AllPairs n) : ∃ w, UniformPairs n w := by
  classical
  let f : AutK → ℕ := fun g => n (embed g)
  have hex : ∃ m : ℕ, ∃ g : AutK, f g = m := ⟨_,1,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec hex
  have hm (g : AutK) : n (embed a) ≤ n (embed g) := by
    change f a ≤ f g
    rw [ha]
    exact Nat.find_min' hex ⟨g,rfl⟩
  choose W hW using h
  have hle (g b : AutK) : W g ≤ W b := by
    let z := g * conjK * (g⁻¹ * a)
    have hg : n (embed a) + n (embed z) = W g := by
      simpa only [mul_inv_cancel_left] using hW g (g⁻¹ * a)
    have hb := hW b (b⁻¹ * z)
    rw [mul_inv_cancel_left] at hb
    have := hm (b * conjK * (b⁻¹ * z))
    omega
  exact ⟨W 1, fun g b => (hW g b).trans (le_antisymm (hle _ _) (hle _ _))⟩

theorem UniformPairs.weight (h : UniformPairs n w) : CM.Weight c w n := by
  intro γ
  simpa only [one_mul,conjK_embed,embed_lift] using h 1 (liftΓ γ)

def StableRight (n : Γ → ℕ) (h : AutK) : Prop :=
  ∀ g : AutK, n (embed (g*h)) = n (embed g)

theorem StableRight.mul {g h : AutK} (hg : StableRight n g) (hh : StableRight n h) :
    StableRight n (g*h) := by
  intro b
  rw [← mul_assoc,hh,hg]

/-- Enough commutators lie in the right stabilizer to force its fixed
elements to commute with complex conjugation under every embedding. -/
theorem UniformPairs.stable (h : UniformPairs n w) (g : AutK) :
    StableRight n ((g*conjK)⁻¹ * (conjK*g)) := by
  intro b
  let a := b * (g*conjK)⁻¹
  have h₁ := h a g
  have h₂ := h (a*g) 1
  rw [mul_one,mul_one,mul_assoc a g,show a * (g*conjK) = b by
    unfold a; rw [inv_mul_cancel_right]] at h₂
  rw [← mul_assoc b,← mul_assoc]
  exact Nat.add_left_cancel (h₁.trans h₂.symm)

theorem UniformPairs.fixed_commutes (h : UniformPairs n w) {z : k}
    (hz : ∀ g : AutK, StableRight n g → g z = z) : Commutes z := by
  intro γ
  let g := liftΓ γ
  have he := congrArg (g*conjK) (hz _ (h.stable g))
  rw [← AlgEquiv.mul_apply,mul_inv_cancel_left,AlgEquiv.mul_apply,
    AlgEquiv.mul_apply,conjK_apply,conjK_apply] at he
  exact congrArg inclusion he.symm

/-- The right stabilizer orbit of α is finite because α is algebraic. -/
theorem finite_stable_orbit (n : Γ → ℕ) (α : k) :
    ∃ s : Finset k, ∀ z : k, z ∈ s ↔ ∃ g : AutK, StableRight n g ∧ g α = z := by
  let S := {z : k | ∃ g : AutK, StableRight n g ∧ g α = z}
  have hf : S.Finite := by
    apply ((minpoly ℚ α).rootSet_finite k).subset
    rintro _ ⟨g,_,rfl⟩
    exact Polynomial.mem_rootSet.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral α), by
        rw [aeval_algHom_apply g α,minpoly.aeval,map_zero]⟩
  exact ⟨hf.toFinset,fun _ => hf.mem_toFinset⟩

def rootProduct (s : Finset k) : Polynomial k := ∏ x ∈ s, (X - C x)

theorem rootProduct_map {L : Type*} [Field L] (f : k →+* L) (s : Finset k) :
    (rootProduct s).map f = ∏ x ∈ s, (X - C (f x)) := by
  unfold rootProduct
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]

theorem rootProduct_stable {s : Finset k} {g : AutK}
    (hg : ∀ x ∈ s, g x ∈ s) (m : ℕ) :
    g ((rootProduct s).coeff m) = (rootProduct s).coeff m := by
  classical
  have hs : s.image g = s := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective s g.injective).symm.le
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hg _ hy
  have hmap : (rootProduct s).map g.toAlgHom.toRingHom = rootProduct s := by
    rw [rootProduct_map]
    calc
      _ = rootProduct (s.image g) := (Finset.prod_image (f := fun x => X - C x)
            g.injective.injOn).symm
      _ = rootProduct s := congrArg _ hs
  change g.toAlgHom.toRingHom ((rootProduct s).coeff m) = _
  rw [← coeff_map,hmap]

/-- The coefficients of a finite orbit polynomial distinguish the orbits. -/
theorem rootProduct_detect {s : Finset k} {α : k} (ha : α ∈ s) (γ δ : Γ)
    (he : ∀ z ∈ (rootProduct s).support.image (rootProduct s).coeff, γ z = δ z) :
    ∃ β ∈ s, γ α = δ β := by
  classical
  let p := rootProduct s
  have hm : p.map γ.toRingHom = p.map δ.toRingHom := by
    ext m
    rw [coeff_map,coeff_map]
    by_cases h : m ∈ p.support
    · exact he _ (Finset.mem_image_of_mem _ h)
    · rw [notMem_support_iff.mp h,map_zero,map_zero]
  have hr : (p.map γ.toRingHom).eval (γ α) = 0 := by
    rw [rootProduct_map,eval_prod]
    exact Finset.prod_eq_zero_iff.mpr ⟨α,ha,by simp⟩
  rw [hm,rootProduct_map,eval_prod] at hr
  obtain ⟨β,hβ,h⟩ := Finset.prod_eq_zero_iff.mp hr
  exact ⟨β,hβ,sub_eq_zero.mp (by simpa using h)⟩

/-- Descent of finite labels. The inputs may lie in an arbitrary number
field. Only the resulting tests need to commute with conjugation. -/
theorem UniformPairs.descend (h : UniformPairs n w) (hf : FiniteInputs n) : ok n := by
  classical
  obtain ⟨α,hα⟩ := hf.single
  obtain ⟨s,hs⟩ := finite_stable_orbit n α
  have ha : α ∈ s := (hs _).mpr ⟨1,fun g => by rw [mul_one],rfl⟩
  refine ⟨(rootProduct s).support.image (rootProduct s).coeff,?_,?_⟩
  · intro z hz
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hz
    refine h.fixed_commutes (fun g hg => rootProduct_stable ?_ m)
    intro x hx
    obtain ⟨b,hb,rfl⟩ := (hs _).mp hx
    exact (hs _).mpr ⟨g*b,hg.mul hb,rfl⟩
  · intro γ δ he
    obtain ⟨β,hβ,hb⟩ := rootProduct_detect ha γ δ he
    obtain ⟨g,hg,rfl⟩ := (hs _).mp hβ
    have h₁ : γ α = embed (liftΓ δ * g) α := hb
    rw [hα _ _ h₁,hg,embed_lift]

theorem Commutes.conjugate {z : k} (hz : Commutes z) (g : AutK) : Commutes (g z) := by
  intro γ
  have hb : bar (g z) = g (bar z) := inclusion.injective (hz (embed g)).symm
  rw [hb]
  exact hz (γ.comp g.toAlgHom)

theorem ok_weight_iff_uniform (n : Γ → ℕ) (w : ℕ) :
    ok n ∧ CM.Weight c w n ↔ FiniteInputs n ∧ UniformPairs n w := by
  constructor
  · rintro ⟨⟨s,hs,h⟩,hw⟩
    refine ⟨⟨s,h⟩,fun g b => ?_⟩
    have he : n (embed (g*conjK*b)) = n (c (embed (g*b))) := by
      apply h
      intro z hz
      exact (hs z hz).conjugate b (embed g)
    rw [he]
    exact hw _
  · rintro ⟨hf,h⟩
    exact ⟨h.descend hf,h.weight⟩

theorem ok_weight_iff_allPairs (n : Γ → ℕ) :
    ok n ∧ (∃ w, CM.Weight c w n) ↔ FiniteInputs n ∧ AllPairs n := by
  constructor
  · rintro ⟨ho,w,hw⟩
    obtain ⟨hf,h⟩ := (ok_weight_iff_uniform n w).mp ⟨ho,hw⟩
    exact ⟨hf,fun g => ⟨w,h g⟩⟩
  · rintro ⟨hf,h⟩
    obtain ⟨w,hw⟩ := h.uniform
    exact ⟨hw.descend hf,w,hw.weight⟩

end PeriodFactor.Numbers.Galois
