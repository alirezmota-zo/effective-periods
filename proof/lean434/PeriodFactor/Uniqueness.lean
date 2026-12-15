import PeriodFactor.Ambient
import PeriodFactor.Length

/-!
# Uniqueness and order of the two parts of a divisor

If there are two different unordered pairs of complementary types, no prime
divides any Tate power. Thus a product of primes cannot conceal any change of
CM label. This argument does not require unique factorization in the ambient
ring. It does not assert a unique decomposition of a label into type indicators.
-/

namespace PeriodFactor
variable {A : Type*} [CommRing A] [IsDomain A]

/-- A prime dividing neither the left divisor nor any of its factors can be
cancelled from the dividend. -/
private theorem strip_prime_list {a b : A} (ps : List A)
    (hp : ∀ p ∈ ps, Prime p ∧ ¬ p ∣ a)
    (hd : a ∣ b * ps.prod) : a ∣ b := by
  induction ps with
  | nil => simpa using hd
  | cons p ps ih =>
    have h := hp p (by simp)
    apply ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, mul_left_comm] at hd
    obtain ⟨z, hz⟩ := hd
    have hdiv : p ∣ a * z := ⟨_, hz.symm⟩
    obtain ⟨u, rfl⟩ := (h.1.dvd_or_dvd hdiv).resolve_left h.2
    rw [mul_left_comm a p u] at hz
    exact ⟨u, mul_left_cancel₀ h.1.ne_zero hz⟩

/-- An entire prime product must divide the second factor if none of the
listed primes divides the first. -/
private theorem strip_other {a b : A} (ps : List A)
    (hp : ∀ p ∈ ps, Prime p ∧ ¬ p ∣ a)
    (hd : ps.prod ∣ a * b) : ps.prod ∣ b := by
  induction ps generalizing b with
  | nil => simp
  | cons p ps ih =>
    have h := hp p (by simp)
    rw [List.prod_cons] at hd
    have hdiv := (dvd_mul_right p ps.prod).trans hd
    obtain ⟨u, rfl⟩ := (h.1.dvd_or_dvd hdiv).resolve_left h.2
    obtain ⟨z, hz⟩ := hd
    rw [mul_left_comm a p u, mul_assoc p ps.prod z] at hz
    have hh : ps.prod ∣ u := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      ⟨z, mul_left_cancel₀ h.1.ne_zero hz⟩
    exact mul_dvd_mul (dvd_refl p) hh

/-- Associated products of primes have the same primes, with multiplicities,
up to order and multiplication by units. -/
theorem match_associated_prime_lists {ps qs : List A}
    (hp : ∀ p ∈ ps, Prime p) (hq : ∀ q ∈ qs, Prime q)
    (he : Associated ps.prod qs.prod) :
    ∃ zs : List A, qs.Perm zs ∧ List.Forall₂ Associated ps zs := by
  obtain ⟨xs, ys, hperm, hmatch, _, hy⟩ := match_prime_factors 1 ps hp qs
    (fun q h => (hq q h).irreducible) (by rw [one_mul]; exact he.symm)
  cases ys with
  | nil => exact ⟨xs, by simpa using hperm, hmatch⟩
  | cons y ys =>
    obtain ⟨hi, hd⟩ := hy y (by simp)
    exact (hi.not_isUnit (isUnit_iff_dvd_one.mpr hd)).elim

namespace CM.System
variable {X : Type*} [Nonempty X] {τ : A} (S : System τ X)
    {n f : X → ℕ} {i j : ℕ} {ps qs : List A} {a b : A}

/-- No prime divides a labelled element. The label is automatically bounded
by its weight and therefore gives a divisor of a Tate power. -/
theorem prime_not_dvd_mu (hh : S.TwoPairs)
    (hn : S.ok n) (hw : Weight S.c i n) {p : A} (hp : Prime p) : ¬ p ∣ S.μ n := by
  have hμ : S.μ n ∣ τ^i :=
    S.dvd_iff.mpr ⟨i, n, hn, hw, fun x => by have := hw x; omega, .rfl⟩
  exact fun h => S.not_prime (h.trans hμ) hh hp

/-- The order on these ambient divisors is the product of the coordinatewise
order on labels and the divisibility order on the prime part. -/
theorem ambient_order (hh : S.TwoPairs)
    (hn : S.ok n) (hw : Weight S.c i n) (hf : S.ok f) (hv : Weight S.c j f)
    (hp : ∀ p ∈ ps, Prime p) (hq : ∀ q ∈ qs, Prime q)
    (ha : Associated a (S.μ n * ps.prod)) (hb : Associated b (S.μ f * qs.prod)) :
    a ∣ b ↔ (∀ x, n x ≤ f x) ∧ ps.prod ∣ qs.prod := by
  constructor
  · intro hd
    have h := ha.dvd'.trans (hd.trans hb.dvd)
    constructor
    · apply (S.mu_dvd_iff hn hw hf hv).mp
      exact strip_prime_list qs
        (fun q h => ⟨hq q h, S.prime_not_dvd_mu hh hn hw (hq q h)⟩)
        ((dvd_mul_right _ _).trans h)
    · exact strip_other ps
        (fun p h => ⟨hp p h, S.prime_not_dvd_mu hh hf hv (hp p h)⟩)
        ((dvd_mul_left _ _).trans h)
  · rintro ⟨hle, hd⟩
    exact ha.dvd.trans ((mul_dvd_mul ((S.mu_dvd_iff hn hw hf hv).mpr hle) hd).trans hb.dvd')

/-- A label is determined exactly by the divisor. Its weight and the selected
multiset of prime classes are also uniquely determined. -/
theorem ambient_unique (hh : S.TwoPairs)
    (hn : S.ok n) (hw : Weight S.c i n) (hf : S.ok f) (hv : Weight S.c j f)
    (hp : ∀ p ∈ ps, Prime p) (hq : ∀ q ∈ qs, Prime q)
    (ha : Associated a (S.μ n * ps.prod)) (hb : Associated b (S.μ f * qs.prod))
    (he : Associated a b) :
    n = f ∧ i = j ∧ ∃ zs : List A, qs.Perm zs ∧ List.Forall₂ Associated ps zs := by
  have h₁ := (S.ambient_order hh hn hw hf hv hp hq ha hb).mp he.dvd
  have h₂ := (S.ambient_order hh hf hv hn hw hq hp hb ha).mp he.dvd'
  have hnf : n = f := funext fun x => Nat.le_antisymm (h₁.1 x) (h₂.1 x)
  refine ⟨hnf, ?_, match_associated_prime_lists hp hq (associated_of_dvd_dvd h₁.2 h₂.2)⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← hw x, ← hv x, hnf]

end CM.System
end PeriodFactor
