import Mathlib.RingTheory.Polynomial.UniqueFactorization


/-!
# Separate a distinguished factor before passing to the ambient ring

The polynomial ring is a UFD, even in an arbitrary set of variables. Only
this small ring needs unique factorization. When τ is irreducible its extracted
exponent is the exact order of divisibility by τ.
-/
namespace PeriodFactor

section
variable {A : Type*} [CommMonoidWithZero A] [UniqueFactorizationMonoid A]

/-- Collect the factors associated to τ, retaining multiplicities of every
other prime. This extraction itself even works for a reducible τ. -/
theorem decompose_except (τ : A) {f : A} (hf : f ≠ 0) :
    ∃ (m : ℕ) (ps : List A), Associated f (τ ^ m * ps.prod) ∧
      ∀ p ∈ ps, Prime p ∧ ¬ Associated p τ := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ a hu => exact ⟨0, [], by simpa using hu, by simp⟩
  | h₃ a p ha hp ih =>
    obtain ⟨m, ps, he, hs⟩ := ih ha
    by_cases h : Associated p τ
    · refine ⟨m+1, ps, ?_, hs⟩
      rw [pow_succ', mul_assoc]
      exact h.mul_mul he
    · refine ⟨m, p :: ps, ?_, ?_⟩
      · rw [List.prod_cons, mul_left_comm]
        exact he.mul_left p
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hp, h⟩
        · exact hs q hq

/-- The extracted exponent is exact for any irreducible τ. -/
theorem extracted_exponent {τ f : A} (hτ : Irreducible τ)
    {m : ℕ} {ps : List A} (he : Associated f (τ ^ m * ps.prod))
    (hp : ∀ p ∈ ps, Prime p ∧ ¬ Associated p τ) :
    τ ^ m ∣ f ∧ ¬ τ ^ (m+1) ∣ f := by
  have ht := UniqueFactorizationMonoid.irreducible_iff_prime.mp hτ
  have hnd : ∀ qs : List A, (∀ p ∈ qs, Prime p ∧ ¬ Associated p τ) → ¬ τ ∣ qs.prod := by
    intro qs
    induction qs with
    | nil => exact fun _ => by simpa using ht.not_dvd_one
    | cons q qs ih =>
      intro h hdiv
      rw [List.prod_cons] at hdiv
      rcases ht.dvd_or_dvd hdiv with hq | hqs
      · have hq' := h q (by simp)
        exact hq'.2 (ht.associated_of_dvd hq'.1 hq).symm
      · exact ih (fun p hmem => h p (List.mem_cons_of_mem _ hmem)) hqs
  refine ⟨(dvd_mul_right _ _).trans he.dvd', ?_⟩
  intro h
  obtain ⟨z, hz⟩ := h.trans he.dvd
  rw [pow_succ, mul_assoc] at hz
  exact hnd ps hp ⟨z, mul_left_cancel₀ (pow_ne_zero _ ht.ne_zero) hz⟩

end

section
variable {σ k : Type*} [Field k]

/-- Split off one variable at a time. Units in the resulting univariate
ring have degree zero, so no variable occurs. -/
theorem polynomial_unit_constant (v : (MvPolynomial σ k)ˣ) :
    ∃ u : k, u ≠ 0 ∧ (v : MvPolynomial σ k) = MvPolynomial.C u := by
  classical
  have h : (v : MvPolynomial σ k).degrees = 0 := by
    apply Multiset.ext.mpr
    intro i
    rw [← MvPolynomial.degreeOf_def, Multiset.count_zero, MvPolynomial.degreeOf_eq_natDegree]
    apply Polynomial.natDegree_eq_zero_of_isUnit
    exact (v.isUnit.map (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm)).map
      (MvPolynomial.optionEquivLeft k _)
  have ht := (v : MvPolynomial σ k).totalDegree_le_degrees_card
  rw [h, Multiset.card_zero] at ht
  have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero ht)
  refine ⟨_, ?_, heq⟩
  intro hz
  rw [hz, map_zero] at heq
  exact v.ne_zero heq

/-- For a polynomial ring the unit multiplying the factorization can be
expressed as an actual nonzero element of the coefficient field. -/
theorem decompose_mvPolynomial (τ : MvPolynomial σ k)
    {f : MvPolynomial σ k} (hf : f ≠ 0) :
    ∃ (u : k) (m : ℕ) (ps : List (MvPolynomial σ k)), u ≠ 0 ∧
      f = MvPolynomial.C u * τ ^ m * ps.prod ∧
      ∀ p ∈ ps, Prime p ∧ ¬ Associated p τ := by
  obtain ⟨m, ps, he, hs⟩ := decompose_except τ hf
  obtain ⟨v, hv⟩ := he.symm
  obtain ⟨u, hu, heq⟩ := polynomial_unit_constant v
  refine ⟨u, m, ps, hu, ?_, hs⟩
  rw [← hv, heq, mul_comm _ (MvPolynomial.C u), mul_assoc]

end
end PeriodFactor
