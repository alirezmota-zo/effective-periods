import CMReduction
import Mathlib.RingTheory.Ideal.Maximal

/-! # Prime ideals detecting the zero coordinates of CM products -/

noncomputable section
namespace PeriodFactor.Numbers.CMPairs
open Galois

def FaceTest (μ : Kind → P) : Prop :=
  ∀ xs : List Kind, tau ∣ (xs.map μ).prod → ∀ γ, 1 ≤ count xs γ

private def zeroProducts (μ : Kind → P) (γ : Γ) : Submonoid P where
  carrier := {b | ∃ xs : List Kind, count xs γ = 0 ∧ (xs.map μ).prod = b}
  one_mem' := ⟨[], rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨xs, hx, rfl⟩ ⟨ys, hy, rfl⟩
    exact ⟨xs ++ ys, by rw [count_append, hx, hy], by rw [List.map_append, List.prod_append]⟩

theorem faces_iff (μ : Kind → P) : FaceTest μ ↔
    ∀ γ : Γ, ∃ p : Ideal P, p.IsPrime ∧ tau ∈ p ∧
      ∀ a : Kind, a.val γ = 0 → μ a ∉ p := by
  constructor
  · intro H γ
    have disj : Disjoint (Ideal.span {tau} : Set P) (zeroProducts μ γ : Set P) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ hx ⟨xs, hz, rfl⟩
      have h := H xs (Ideal.mem_span_singleton.mp hx) γ
      omega
    obtain ⟨p, hp, hle, hd⟩ := (Ideal.span {tau}).exists_le_prime_disjoint (zeroProducts μ γ) disj
    refine ⟨p, hp, hle (Ideal.subset_span (Set.mem_singleton _)), ?_⟩
    intro a ha hm
    exact Set.disjoint_left.mp hd hm ⟨[a], by simp [ha], by simp⟩
  · intro H xs hd γ
    obtain ⟨p, hp, ht, hμ⟩ := H γ
    have pos (ys : List Kind) : (ys.map μ).prod ∈ p → 1 ≤ count ys γ := by
      induction ys with
      | nil => exact fun h => (hp.one_notMem h).elim
      | cons a ys ih =>
        rw [List.map_cons, List.prod_cons, count_cons]
        intro h
        rcases hp.mem_or_mem h with ha | hy
        · have hne : a.val γ ≠ 0 := fun hz => hμ a hz ha
          omega
        · have := ih hy
          omega
    apply pos
    obtain ⟨b, hb⟩ := hd
    rw [hb]
    exact p.mul_mem_right b ht

end PeriodFactor.Numbers.CMPairs
