import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Data.List.Forall2

/-!
# The length and shape of every factorization

A degree is needed only on divisors of powers of a single element τ. Its values
elsewhere are immaterial. No global unique factorization or atomicity is used.
The relation `Associated` allows arbitrary unit multiples of the product.
-/

namespace PeriodFactor

variable {A : Type*} [CommMonoidWithZero A]

/-- A local additive degree with τ of degree two and atoms of degree one. -/
structure TateDegree (τ : A) where
  degree : A → ℕ
  tate : degree τ = 2
  mul : ∀ {x y : A} {m : ℕ}, x * y ∣ τ ^ m → degree (x * y) = degree x + degree y
  atom : ∀ {x : A} {m : ℕ}, x ∣ τ ^ m → Irreducible x → degree x = 1

section
variable [IsCancelMulZero A]

private theorem extract_prime {p : A} (hp : Prime p) (qs : List A)
    (hq : ∀ q ∈ qs, Irreducible q) (hd : p ∣ qs.prod) :
    ∃ (q : A) (rs : List A), Associated p q ∧ qs.Perm (q :: rs) := by
  induction qs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons q qs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_or_dvd hd with he | he
    · exact ⟨q, qs, hp.irreducible.associated_of_dvd (hq q (by simp)) he, .refl _⟩
    · obtain ⟨r, rs, hr, hperm⟩ := ih (fun x h => hq x (List.mem_cons_of_mem _ h)) he
      exact ⟨r, q :: rs, hr, (hperm.cons q).trans (List.Perm.swap _ _ _)⟩

/-- The given primes, including their multiplicities, must occur up to units.
After they are removed, the remaining factors have product associated to t. -/
theorem match_prime_factors (t : A) (ps : List A) (hp : ∀ p ∈ ps, Prime p)
    (qs : List A) (hq : ∀ q ∈ qs, Irreducible q)
    (he : Associated qs.prod (t * ps.prod)) :
    ∃ xs ys : List A, qs.Perm (xs ++ ys) ∧ List.Forall₂ Associated ps xs ∧
      Associated ys.prod t ∧ (∀ y ∈ ys, Irreducible y ∧ y ∣ t) := by
  induction ps generalizing qs with
  | nil =>
    rw [List.prod_nil, mul_one] at he
    exact ⟨[], qs, .refl _, .nil, he, fun y hy => ⟨hq y hy, (List.dvd_prod hy).trans he.dvd⟩⟩
  | cons p ps ih =>
    have hp₀ := hp p (by simp)
    rw [List.prod_cons, mul_left_comm] at he
    have hd := (dvd_mul_right p (t * ps.prod)).trans he.dvd'
    obtain ⟨q, rs, hpq, hperm⟩ := extract_prime hp₀ qs hq hd
    have hr : ∀ r ∈ rs, Irreducible r :=
      fun r h => hq r (hperm.mem_iff.mpr (List.mem_cons_of_mem _ h))
    rw [hperm.prod_eq, List.prod_cons] at he
    obtain ⟨u, hu⟩ := (hpq.mul_right rs.prod).trans he
    rw [mul_assoc] at hu
    have he' : Associated rs.prod (t * ps.prod) := ⟨u, mul_left_cancel₀ hp₀.ne_zero hu⟩
    obtain ⟨xs, ys, h1, h2, h3, h4⟩ :=
      ih (fun r h => hp r (List.mem_cons_of_mem _ h)) rs hr he'
    exact ⟨q :: xs, ys, hperm.trans (h1.cons q), .cons hpq h2, h3, h4⟩

/-- If a splitting of τ into two atoms is given, an explicit factorization
exists for every m, even if no general existence theorem is available in A. -/
theorem tate_factorization_exists {τ : A}
    (hs : ∃ a b : A, τ = a * b ∧ Irreducible a ∧ Irreducible b)
    (m : ℕ) (ps : List A) (hp : ∀ p ∈ ps, Prime p) :
    ∃ qs : List A, qs.prod = τ ^ m * ps.prod ∧
      (∀ q ∈ qs, Irreducible q) ∧ qs.length = ps.length + 2 * m := by
  obtain ⟨a, b, ht, ha, hb⟩ := hs
  refine ⟨(List.replicate m a ++ List.replicate m b) ++ ps, ?_, ?_, ?_⟩
  · rw [List.prod_append, List.prod_append, List.prod_replicate, List.prod_replicate,
        ht, mul_pow]
  · intro q hq
    rcases List.mem_append.mp hq with hab | h
    · rcases List.mem_append.mp hab with h | h
      · exact (List.mem_replicate.mp h).2.symm ▸ ha
      · exact (List.mem_replicate.mp h).2.symm ▸ hb
    · exact (hp q h).irreducible
  · simp only [List.length_append, List.length_replicate]
    omega

end

namespace TateDegree
variable {τ : A} (D : TateDegree τ)

@[simp] theorem degree_one : D.degree 1 = 0 := by
  have h := D.mul (x := 1) (y := 1) (m := 0) (by simp)
  rw [mul_one] at h
  omega

theorem degree_unit (u : Aˣ) : D.degree ↑u = 0 := by
  have h := D.mul (x := ↑u) (y := ↑(u⁻¹)) (m := 0) (by simp)
  rw [Units.mul_inv, D.degree_one] at h
  omega

theorem degree_associated {x y : A} {m : ℕ} (h : Associated x y) (hd : y ∣ τ ^ m) :
    D.degree x = D.degree y := by
  obtain ⟨u, rfl⟩ := h
  rw [D.mul hd, D.degree_unit, Nat.add_zero]

theorem degree_power (m : ℕ) : D.degree (τ ^ m) = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, D.mul (m := m+1) (by rw [pow_succ]), D.tate, ih]
    omega

theorem degree_prod {qs : List A} (hq : ∀ q ∈ qs, Irreducible q)
    {m : ℕ} (hd : qs.prod ∣ τ ^ m) : D.degree qs.prod = qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons] at hd
    have hq₀ := D.atom ((dvd_mul_right q qs.prod).trans hd) (hq q (by simp))
    have hqs := ih (fun r h => hq r (List.mem_cons_of_mem _ h))
      ((dvd_mul_left qs.prod q).trans hd)
    rw [List.prod_cons, D.mul hd, hq₀, hqs, List.length_cons, Nat.add_comm]

/-- Atomicity and half-factoriality extend to *all* divisors of τ^m once
degree zero on that interval detects units. Strict decrease of degree gives
termination of the splitting argument, so atomicity is not assumed. -/
theorem divisor_factorizations {m : ℕ}
    (hzero : ∀ x : A, x ∣ τ ^ m → D.degree x = 0 → IsUnit x)
    {t : A} (ht : t ∣ τ ^ m) :
    (∃ qs : List A, Associated qs.prod t ∧ ∀ q ∈ qs, Irreducible q) ∧
    (∀ qs : List A, Associated qs.prod t → (∀ q ∈ qs, Irreducible q) →
        qs.length = D.degree t) := by
  constructor
  · suffices aux : ∀ (n : ℕ) (a : A), a ∣ τ ^ m → D.degree a = n →
        ∃ qs : List A, Associated qs.prod a ∧ ∀ q ∈ qs, Irreducible q by
      exact aux _ t ht rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha hn
      by_cases hu : IsUnit a
      · exact ⟨[], (associated_one_iff_isUnit.mpr hu).symm, by simp⟩
      rcases irreducible_or_factor hu with hi | ⟨x, y, hx, hy, rfl⟩
      · exact ⟨[a], by simp, by simpa using hi⟩
      have hdx := (dvd_mul_right x y).trans ha
      have hdy := (dvd_mul_left y x).trans ha
      have hnx : D.degree x ≠ 0 := fun h => hx (hzero x hdx h)
      have hny : D.degree y ≠ 0 := fun h => hy (hzero y hdy h)
      rw [D.mul ha] at hn
      obtain ⟨xs, ex, ix⟩ := ih (D.degree x) (by omega) x hdx rfl
      obtain ⟨ys, ey, iy⟩ := ih (D.degree y) (by omega) y hdy rfl
      refine ⟨xs ++ ys, ?_, ?_⟩
      · rw [List.prod_append]
        exact ex.mul_mul ey
      · intro q hq
        exact (List.mem_append.mp hq).elim (ix q) (iy q)
  · intro qs he hi
    exact (D.degree_prod hi (he.dvd.trans ht)).symm.trans (D.degree_associated he ht)

include D

/-- A necessary test of any numerical interpretation of this degree. -/
theorem not_isUnit : ¬ IsUnit τ := by
  rintro ⟨u, hu⟩
  have h := D.degree_unit u
  rw [hu, D.tate] at h
  contradiction

variable [IsCancelMulZero A]

/-- Every complete factorization has precisely the advertised prime part
and a complementary list of 2m degree-one divisors of τ^m. -/
theorem factor_shape (m : ℕ) (ps : List A) (hp : ∀ p ∈ ps, Prime p)
    (qs : List A) (hq : ∀ q ∈ qs, Irreducible q)
    (he : Associated qs.prod (τ ^ m * ps.prod)) :
    ∃ xs ys : List A, qs.Perm (xs ++ ys) ∧ List.Forall₂ Associated ps xs ∧
      Associated ys.prod (τ ^ m) ∧ ys.length = 2 * m ∧
      (∀ y ∈ ys, Irreducible y ∧ y ∣ τ ^ m ∧ D.degree y = 1) := by
  obtain ⟨xs, ys, hperm, hx, hy, hd⟩ := match_prime_factors _ ps hp qs hq he
  refine ⟨xs, ys, hperm, hx, hy, ?_, ?_⟩
  · rw [← D.degree_prod (fun y h => (hd y h).1) hy.dvd,
        D.degree_associated hy (dvd_refl (τ ^ m)), D.degree_power]
  · exact fun y h => ⟨(hd y h).1, (hd y h).2, D.atom (hd y h).2 (hd y h).1⟩

/-- The length is fixed even when the factors are not unique. -/
theorem factor_length (m : ℕ) (ps : List A) (hp : ∀ p ∈ ps, Prime p)
    (qs : List A) (hq : ∀ q ∈ qs, Irreducible q)
    (he : Associated qs.prod (τ ^ m * ps.prod)) :
    qs.length = ps.length + 2 * m := by
  obtain ⟨xs, ys, hperm, hx, _, hy, _⟩ := D.factor_shape m ps hp qs hq he
  rw [hperm.length_eq, List.length_append, ← hx.length_eq, hy]

/-- Version with an explicit unit in the element to be factored. -/
theorem factor_length_unit {u : A} (hu : IsUnit u) (m : ℕ) (ps : List A)
    (hp : ∀ p ∈ ps, Prime p) (qs : List A) (hq : ∀ q ∈ qs, Irreducible q)
    (he : qs.prod = u * τ ^ m * ps.prod) :
    qs.length = ps.length + 2 * m := by
  apply D.factor_length m ps hp qs hq
  rw [he, mul_assoc]
  exact associated_unit_mul_left _ _ hu

end TateDegree
end PeriodFactor
