import PeriodFactor.Numbers
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Finsupp.Encodable

/-!
# Countability from the numerical integral presentation

The real integration domains are given by finite Boolean formulas over rational
polynomials. The image of the countable set of such presentations covers all
generators, and adjoining them over the algebraic numbers preserves countability.
-/

namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial
noncomputable section

theorem countable_k : Countable k := by
  have h : Set.Countable (algebraicClosure ℚ ℂ : Set ℂ) :=
    (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx
  exact h.to_subtype

private local instance poly_countable {R σ : Type*} [CommSemiring R]
    [Countable R] [Countable σ] : Countable (MvPolynomial σ R) :=
  (AddMonoidAlgebra.coeffEquiv (R := R) (M := σ →₀ ℕ)).injective.countable

private abbrev Pair (n : ℕ) :=
  MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ

/-- Domains expressible at bounded formula depth. -/
private def level (n : ℕ) : ℕ → Set (Set (Fin n → ℝ))
  | 0 => range (fun p : Pair n => {x | aeval x p.1 < aeval x p.2}) ∪
      range (fun p : Pair n => {x | aeval x p.1 ≤ aeval x p.2})
  | m+1 =>
    let s := level n m
    s ∪ (image2 (· ∩ ·) s s ∪ (image2 (· ∪ ·) s s ∪ ((·ᶜ) '' s)))

private theorem level_countable (n d : ℕ) : (level n d).Countable := by
  induction d with
  | zero => exact (countable_range _).union (countable_range _)
  | succ d h => exact h.union ((h.image2 h _).union ((h.image2 h _).union (h.image _)))

private theorem level_mono (n : ℕ) : Monotone (level n) :=
  monotone_nat_of_le_succ (fun _ _ hs => Or.inl hs)

private theorem bounded {n : ℕ} {s : Set (Fin n → ℝ)} (hs : Semi n s) :
    ∃ d, s ∈ level n d := by
  induction hs with
  | lt p q => exact ⟨0,Or.inl ⟨(p,q),rfl⟩⟩
  | le p q => exact ⟨0,Or.inr ⟨(p,q),rfl⟩⟩
  | inter _ _ h₁ h₂ =>
    obtain ⟨i,hi⟩ := h₁
    obtain ⟨j,hj⟩ := h₂
    exact ⟨max i j + 1, Or.inr (Or.inl ⟨_,level_mono n (le_max_left _ _) hi,
      _,level_mono n (le_max_right _ _) hj,rfl⟩)⟩
  | union _ _ h₁ h₂ =>
    obtain ⟨i,hi⟩ := h₁
    obtain ⟨j,hj⟩ := h₂
    exact ⟨max i j + 1, Or.inr (Or.inr (Or.inl ⟨_,level_mono n (le_max_left _ _) hi,
      _,level_mono n (le_max_right _ _) hj,rfl⟩))⟩
  | compl _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i+1,Or.inr (Or.inr (Or.inr ⟨_,hi,rfl⟩))⟩

theorem countable_semi (n : ℕ) : Set.Countable {s | Semi n s} := by
  apply (countable_iUnion (level_countable n)).mono
  intro s hs
  exact mem_iUnion.mpr (bounded hs)

theorem countable_generators : generators.Countable := by
  let vals (n : ℕ) (s : Set (Fin n → ℝ)) (p : Pair n) : ℂ :=
    ((∫ x in s, aeval x p.1 / aeval x p.2 : ℝ) : ℂ)
  have h (n : ℕ) :
      (⋃ s ∈ {s | Semi n s}, range (vals n s)).Countable :=
    (countable_semi n).biUnion (fun _ _ => countable_range _)
  apply (countable_iUnion h).mono
  rintro _ ⟨n,s,p,q,hs,_,_,rfl⟩
  exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨s,hs,⟨(p,q),rfl⟩⟩⟩

theorem countable_P : Countable P := by
  letI : Countable k := countable_k
  letI : Countable generators := countable_generators.to_subtype
  have h : Set.Countable (P : Set ℂ) := by
    rw [P,Algebra.adjoin_eq_range,AlgHom.coe_range]
    exact countable_range _
  exact h.to_subtype

end
end PeriodFactor.Numbers
