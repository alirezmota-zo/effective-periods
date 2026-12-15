import PeriodFactor.MovingBasis

/-! # Replacing arbitrary well-founded priorities by local natural heights -/
namespace PeriodFactor.Moving
open Finset
variable {σ Λ : Type*} [LT Λ] [WellFoundedLT Λ]

theorem row_height (w : σ → Λ) (S : σ → Finset σ) :
    ∃ h : σ → ℕ, ∀ i j, i ∈ S j → w i < w j → h i < h j := by
  classical
  let R : σ → σ → Prop := fun i j => w i < w j
  let wf : WellFounded R := InvImage.wf w wellFounded_lt
  let F (j : σ) (prev : ∀ i, R i j → ℕ) :=
    (S j).sup (fun i => if hi : R i j then prev i hi else 0) + 1
  let h := wf.fix (C := fun _ => ℕ) F
  refine ⟨h,fun i j hij hl => ?_⟩
  have he : h j = (S j).sup (fun i => if _ : R i j then h i else 0) + 1 :=
    wf.fix_eq (C := fun _ => ℕ) F j
  rw [he]
  apply Nat.lt_succ_of_le
  have H := le_sup (f := fun i => if _ : R i j then h i else 0) hij
  simpa only [dif_pos (show R i j from hl)] using H

end PeriodFactor.Moving

noncomputable section
namespace PeriodFactor.Moving
variable {k A M σ Λ : Type*} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [LinearOrder Λ] [WellFoundedLT Λ]

structure Responses (k M Λ : Type*) [Field k] [Algebra k A] [AddCommGroup M] [Module k M]
    [LinearOrder Λ] (y : σ → A) (τ : A) where
  w : σ → Λ
  L : Λ → Submodule k M
  mono : Monotone L
  z : σ → M
  earlier : ∀ j s, w j < s → z j ∈ L s
  rank : A → ℕ
  d : (M →ₗ[k] k) → A → A
  finite : ∀ a, ∃ t : Finset M, ∀ l : M →ₗ[k] k, (∀ b ∈ t, l b = 0) → d l a = 0
  add : ∀ i (l : M →ₗ[k] k), L (w i) ≤ LinearMap.ker l →
    ∀ a b, d l (a+b) = d l a + d l b
  mul : ∀ i (l : M →ₗ[k] k), L (w i) ≤ LinearMap.ker l →
    ∀ a b, d l (a*b) = a * d l b + d l a * b
  drop : ∀ i (l : M →ₗ[k] k), L (w i) ≤ LinearMap.ker l →
    ∀ a, d l a ≠ 0 → rank (d l a) < rank a
  tate : ∀ i (l : M →ₗ[k] k), L (w i) ≤ LinearMap.ker l → d l τ = 0
  stable : ∀ i (l : M →ₗ[k] k), L (w i) ≤ LinearMap.ker l →
    ∀ j, d l (y j) ∈ Algebra.adjoin k (insert τ (Set.range y))
  lead : ∀ j (l : M →ₗ[k] k), L (w j) ≤ LinearMap.ker l →
    d l (y j) = algebraMap k A (l (z j))

namespace Responses
variable {y : σ → A} {τ : A} (B : Responses k M Λ y τ)

theorem solve (q : M →ₗ[k] (σ →₀ k)) (hq : ∀ j, q (B.z j) = Finsupp.single j 1)
    (hL : ∀ i z, z ∈ B.L (B.w i) → q z i = 0) :
    Nonempty (Triangular k y τ) := by
  classical
  let l (i : σ) : M →ₗ[k] k := (Finsupp.lapply i).comp q
  have kills (i : σ) : B.L (B.w i) ≤ LinearMap.ker (l i) := fun z h => hL i z h
  choose T hT using B.finite
  let S (a : A) := (T a).biUnion fun z => (q z).support
  have sparse (i : σ) (a : A) (hi : i ∉ S a) : B.d (l i) a = 0 := by
    apply hT a
    intro z hz
    by_contra he
    exact hi (Finset.mem_biUnion.mpr ⟨z,hz,Finsupp.mem_support_iff.mpr he⟩)
  obtain ⟨h,hh⟩ := row_height B.w (S ∘ y)
  refine ⟨⟨h,B.rank,fun i => B.d (l i),S,sparse,fun i => B.add _ _ (kills i),
    fun i => B.mul _ _ (kills i),fun i => B.drop _ _ (kills i),?_,?_,
    fun i => B.stable _ _ (kills i),fun i => B.tate _ _ (kills i)⟩⟩
  · intro i
    change B.d (l i) (y i) = 1
    rw [B.lead i _ (kills i)]
    change algebraMap k A (q (B.z i) i) = 1
    rw [hq,Finsupp.single_eq_same,map_one]
  · intro i j hij hle
    by_cases hm : i ∈ S (y j)
    · have hw : B.w j ≤ B.w i := le_of_not_gt fun e => (hh i j hm e).not_ge hle
      change B.d (l i) (y j) = 0
      rw [B.lead j _ ((B.mono hw).trans (kills i))]
      change algebraMap k A (q (B.z j) i) = 0
      rw [hq,Finsupp.single_eq_of_ne hij,map_zero]
    exact sparse i _ hm

end Responses
end PeriodFactor.Moving
