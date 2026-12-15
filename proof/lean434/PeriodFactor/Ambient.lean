import PeriodFactor.Peel
import PeriodFactor.Divisor

/-!
# All divisors of a product with a Tate power

The quantified factors are elements of the entire ambient ring. No unique
factorization assumption is made on this ring. The `CM.System` argument
carries the geometric input about divisors of Tate powers.
-/
namespace PeriodFactor.CM.System

variable {A X : Type*} [CommRing A] [IsDomain A] {τ : A} (S : System τ X)

/-- Every divisor can take any sublist of the given primes (respecting
multiplicities) and a monomial with bounded balanced label, up to a unit.
Conversely every such choice is an actual divisor. -/
theorem ambient_dvd_iff (a : A) (m : ℕ) (ps : List A) (hp : ∀ p ∈ ps, Prime p) :
    a ∣ τ^m * ps.prod ↔ ∃ (xs ys : List A) (w : ℕ) (n : X → ℕ),
      (xs ++ ys).Perm ps ∧ S.ok n ∧ Weight S.c w n ∧ (∀ x, n x ≤ m) ∧
      Associated a (S.μ n * xs.prod) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨xs, ys, u, v, hperm, ha, _, huv⟩ :=
      allocate_primes ps hp (τ ^ m) a b hb.symm
    obtain ⟨w, n, hn, hw, hle, hu⟩ := S.dvd_iff.mp (show u ∣ τ ^ m from ⟨v, huv.symm⟩)
    refine ⟨xs, ys, w, n, hperm, hn, hw, hle, ?_⟩
    rw [ha]
    exact hu.mul_right xs.prod
  · rintro ⟨xs, ys, w, n, hperm, hn, hw, hle, ha⟩
    have hμ : S.μ n ∣ τ ^ m := S.dvd_iff.mpr ⟨w, n, hn, hw, hle, .rfl⟩
    have hxs : xs.prod ∣ ps.prod := ⟨ys.prod, by rw [← hperm.prod_eq, List.prod_append]⟩
    exact ha.dvd.trans (mul_dvd_mul hμ hxs)

/-- Unit multiples have precisely the same divisors. This includes any
nonzero scalar in a coefficient field of the ambient ring. -/
theorem ambient_dvd_associated (a f : A) (m : ℕ) (ps : List A)
    (hp : ∀ p ∈ ps, Prime p) (hf : Associated f (τ^m * ps.prod)) :
    a ∣ f ↔ ∃ (xs ys : List A) (w : ℕ) (n : X → ℕ),
      (xs ++ ys).Perm ps ∧ S.ok n ∧ Weight S.c w n ∧ (∀ x, n x ≤ m) ∧
      Associated a (S.μ n * xs.prod) := by
  rw [← S.ambient_dvd_iff a m ps hp]
  exact ⟨fun h => h.trans hf.dvd, fun h => h.trans hf.dvd'⟩

end PeriodFactor.CM.System
