import PeriodFactor.Descent

/-!
For exponential transports the Euler identity for a polynomial family gives
a recurrence involving only smaller degrees. No commutation is required
between the operators in different directions. The geometric construction of
the recurrence is separate from this purely algebraic proof.
-/
namespace PeriodFactor
open MvPolynomial
noncomputable section
variable {A B ι : Type*} [CommRing A] [CommRing B]

/-- The total degree of a multi-index. -/
def orderOfIndex (m : ι →₀ ℕ) := m.sum (fun _ n => n)

/-- A predecessor formulation of the Euler identity. At positive total degree
n, n times the indicated coefficient is a sum of coefficients of degree n-1,
evaluated on first variations. The finite sum need not contain all indices. -/
structure EulerData (F : A →+* MvPolynomial ι A) (D : ι → A → A) : Prop where
  initial (a : A) (m : ι →₀ ℕ) (h : orderOfIndex m = 0) : (F a).coeff m = a
  linear (a : A) (i : ι) : (F a).coeff (Finsupp.single i 1) = D i a
  step (a : A) (m : ι →₀ ℕ) (n : ℕ) (h : orderOfIndex m = n + 1) :
    ∃ (s : Finset ι) (pred : ι → ι →₀ ℕ), (∀ i ∈ s, orderOfIndex (pred i) = n) ∧
      ((↑(n + 1) : A) * (F a).coeff m) = ∑ i ∈ s, (F (D i a)).coeff (pred i)

variable [IsDomain B] [CharZero B] (π : A →+* B)
  {F : A →+* MvPolynomial ι A} {D : ι → A → A}

theorem EulerData.preserve (E : EulerData F D)
    (hd : ∀ i a, π a = 0 → π (D i a) = 0) (a : A) (ha : π a = 0) :
    MvPolynomial.map π (F a) = 0 := by
  have aux : ∀ n : ℕ, ∀ (m : ι →₀ ℕ), orderOfIndex m = n →
      ∀ b : A, π b = 0 → π ((F b).coeff m) = 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm b hb
      rwa [E.initial b m hm]
    | succ n ih =>
      intro m hm b hb
      obtain ⟨s, f, hs, hstep⟩ := E.step b m n hm
      have h := congrArg π hstep
      rw [map_mul, map_natCast, map_sum] at h
      have hz := Finset.sum_eq_zero (s := s)
        (f := fun i => π ((F (D i b)).coeff (f i)))
        (fun i hi => ih (f i) (hs i hi) (D i b) (hd i b hb))
      exact (mul_eq_zero.mp (h.trans hz)).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  apply MvPolynomial.ext
  intro m
  rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact aux _ m rfl a ha

variable {y : ι → A} (T : Transport y)

/-- The necessary and sufficient first-order test for this exponential lift. -/
theorem stable_iff_first_order (ef : EulerData T.fwd D)
    (er : EulerData T.rev (fun i a => -D i a)) :
    Transport.Stable π T ↔ ∀ i a, π a = 0 → π (D i a) = 0 := by
  constructor
  · intro h i a ha
    rw [← ef.linear a i, ← coeff_map, h.1 a ha, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · intro h
    exact ⟨ef.preserve π h, er.preserve π fun i a ha => by rw [map_neg, h i a ha, neg_zero]⟩

end
end PeriodFactor
