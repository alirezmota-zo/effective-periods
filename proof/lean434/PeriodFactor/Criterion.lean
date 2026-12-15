import PeriodFactor.Analytic
import PeriodFactor.Torus
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Numerical tests at the boundary of the factorization theorem

The initial tests are unconditional implications in the actual period ring.
The power tests explicitly require an additional hypothesis. A CM system
controls integral roots, while the statement for arbitrary denominators uses
a polynomial map. Evaluation at a single grading suffices in the latter case.
-/
noncomputable section

namespace PeriodFactor.Criterion
open Numbers (P tau)
open Polynomial
open scoped Real

theorem dvd_iff_div_mem {x : P} (hx : x ≠ 0) (y : P) :
    x ∣ y ↔ (y : ℂ) / (x : ℂ) ∈ P := by
  have h : (x : ℂ) ≠ 0 := fun he => hx (Subtype.ext he)
  constructor
  · rintro ⟨b, rfl⟩
    change (x : ℂ) * (b : ℂ) / (x : ℂ) ∈ P
    rw [mul_div_cancel_left₀ _ h]
    exact b.property
  · intro hd
    refine ⟨⟨_, hd⟩, Subtype.ext ?_⟩
    exact (mul_div_cancel₀ (y : ℂ) h).symm

/-- Even the nonunit conclusion for the Tate element rules out 1/π. -/
theorem tate_unit_iff : IsUnit tau ↔ (1 : ℂ) / π ∈ P := by
  rw [isUnit_iff_dvd_one, dvd_iff_div_mem Numbers.tau_ne_zero]
  change (1 : ℂ) / (2 * (π : ℂ) * Complex.I) ∈ P ↔ _
  have hc : IsAlgebraic ℚ (2 * Complex.I) :=
    (show IsAlgebraic ℚ (2 : ℂ) by simpa using
      (isAlgebraic_nat (R := ℚ) (A := ℂ) 2)).mul (Complex.isIntegral_I ℚ).isAlgebraic
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · intro h
    convert P.mul_mem (Numbers.algebraic_mem hc) h using 1
    field_simp [hp, Complex.I_ne_zero]
  · intro h
    convert P.mul_mem (Numbers.algebraic_mem hc.inv) h using 1
    field_simp [hp, Complex.I_ne_zero]

/-- Necessary ratio test for any prime dividing the Tate period. -/
theorem prime_ratio {x : P} (hx : Prime x) (hd : x ∣ tau)
    {q : ℚ} (hq : 0 < q) (hq' : q < 1 / 2) :
    Analytic.first q / (x : ℂ) ∈ P ∨ Analytic.second q / (x : ℂ) ∈ P := by
  rw [← Analytic.complementary_periods hq hq'] at hd
  exact (hx.dvd_or_dvd hd).imp ((dvd_iff_div_mem hx.ne_zero _).mp)
    ((dvd_iff_div_mem hx.ne_zero _).mp)

/-- For the first factor of one decomposition, two failures of membership
from a second decomposition witness nonprimality. Mere inequality cannot
supply these failures. -/
theorem beta_not_prime_of_ratios {p q : ℚ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hq : 0 < q) (hq' : q < 1 / 2)
    (h₁ : Analytic.first q / Analytic.first p ∉ P)
    (h₂ : Analytic.second q / Analytic.first p ∉ P) :
    ¬ Prime (Analytic.leftP p hp hp') := by
  intro hx
  have hd : Analytic.leftP p hp hp' ∣ tau :=
    ⟨_, (Analytic.complementary_periods hp hp').symm⟩
  exact (prime_ratio hx hd hq hq').elim h₁ h₂

section Labels

variable {X : Type*} (S : CM.System tau X)

private theorem label_power {a : P} {w : ℕ} {f : X → ℕ}
    (hf : S.ok f) (hw : CM.Weight S.c w f) (ha : Associated a (S.μ f)) (n : ℕ) :
    S.ok (fun x => n * f x) ∧ CM.Weight S.c (n * w) (fun x => n * f x) ∧
      Associated (a ^ n) (S.μ (fun x => n * f x)) := by
  induction n with
  | zero =>
    simp only [zero_mul, pow_zero]
    exact ⟨S.const_ok 0, fun _ => rfl, S.zero.symm⟩
  | succ n ih =>
    simp only [Nat.succ_mul, pow_succ]
    refine ⟨S.add_ok ih.1 hf, ?_, (ih.2.2.mul_mul ha).trans (S.mul ih.1 ih.2.1 hf hw)⟩
    intro x
    dsimp only
    have hh := ih.2.1 x
    dsimp only at hh
    have := hw x
    omega

variable [Nonempty X]
include S

theorem reciprocal_pi_not_mem : (1 : ℂ) / π ∉ P := by
  intro h
  have hu := tate_unit_iff.mpr h
  have hd : tau ∣ tau ^ 1 := by simp
  have hz := (S.isUnit_iff hd).mp hu
  rw [S.degree_tate] at hz
  contradiction

/-- A CM system already forces saturation for roots of Tate powers in P,
even if equality holds only up to a unit. -/
theorem root_exponent {a : P} {m n : ℕ} (hn : 0 < n)
    (h : Associated (a ^ n) (tau ^ m)) : n ∣ m ∧ Associated a (tau ^ (m / n)) := by
  obtain ⟨w, f, hf, hw, ha⟩ := S.cover ((dvd_pow_self a hn.ne').trans h.dvd)
  obtain ⟨ho, hh, hu⟩ := label_power S hf hw ha n
  have he : (fun x => n * f x) = (fun _ => m) :=
    S.inj ho hh (S.const_ok m) (j := 2*m) (fun _ => (two_mul m).symm)
      (hu.symm.trans (h.trans (S.power m)))
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨f x, (congrFun he x).symm⟩, ?_⟩
  have hf' : f = fun _ => m / n := by
    funext y
    change f y = m / n
    rw [← show n * f y = m from congrFun he y, Nat.mul_div_cancel_left _ hn]
  rw [hf'] at ha
  exact ha.trans (S.power _).symm

theorem integral_root_iff {m n : ℕ} (hn : 0 < n) :
    (∃ a : P, a ^ n = tau ^ m) ↔ n ∣ m := by
  constructor
  · rintro ⟨a, ha⟩
    exact (root_exponent S hn (show Associated (a ^ n) (tau ^ m) by rw [ha])).1
  · rintro ⟨k, rfl⟩
    exact ⟨tau ^ k, by rw [mul_comm, pow_mul]⟩

end Labels

/-- One polynomial grading of degree one on τ obstructs fractional roots.
This requires only that nonzero elements have nonzero images. -/
theorem fraction_root_iff {D : Type*} [CommRing D] [IsDomain D]
    (F : P →+* Polynomial D) (hi : Function.Injective F) (ht : (F tau).natDegree = 1)
    (m n : ℕ) :
    (∃ z : FractionRing P, z ^ n = (algebraMap P (FractionRing P) tau) ^ m) ↔ n ∣ m := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := P) z
    have hb' : algebraMap P (FractionRing P) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    rw [div_pow, div_eq_iff (pow_ne_zero n hb'), ← map_pow, ← map_pow, ← map_pow,
      ← map_mul] at hz
    have h := congrArg (fun u => (F u).natDegree) (IsFractionRing.injective P _ hz)
    have ht' := (map_ne_zero_iff F hi).mpr Numbers.tau_ne_zero
    have hb'' := (map_ne_zero_iff F hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    rw [map_mul, map_pow, map_pow, map_pow, natDegree_mul (pow_ne_zero _ ht')
      (pow_ne_zero _ hb''), natDegree_pow, natDegree_pow, natDegree_pow, ht, mul_one] at h
    rw [Nat.dvd_add_iff_left (dvd_mul_right n (F b).natDegree), ← h]
    exact dvd_mul_right _ _
  · rintro ⟨k, rfl⟩
    exact ⟨algebraMap P (FractionRing P) tau ^ k, by rw [mul_comm, pow_mul]⟩

/-- The polynomial action at any one index of the torus data suffices. -/
theorem torus_fraction_root_iff {D I X : Type*} [CommRing D] [IsDomain D]
    (F : CM.Torus Numbers.k D I X tau) (x : X) (m n : ℕ) :
    (∃ z : FractionRing P, z ^ n = (algebraMap P (FractionRing P) tau) ^ m) ↔ n ∣ m := by
  apply fraction_root_iff (F.T x)
  · intro u v he
    apply F.embedding
    rw [← F.at_one x u, ← F.at_one x v, he]
  · rw [F.scale_assoc (F.const_ok 1) (w := 2) (fun _ => rfl) F.tate x]
    exact natDegree_monomial_eq _ ((map_ne_zero_iff F.ι F.embedding).mpr Numbers.tau_ne_zero)

/-! ## Concrete test at the square root of π -/

private def rotate (a : P) : P :=
  (1 + (⟨Complex.I, Numbers.I_mem⟩ : P)) * a

private theorem rotate_sq {a b : P} (h : (a : ℂ) = (Real.sqrt π : ℂ) * (b : ℂ)) :
    rotate a ^ 2 = tau * b ^ 2 := by
  have hp : (Real.sqrt π : ℂ) ^ 2 = (π : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hi : (1 + Complex.I) ^ 2 = 2 * Complex.I := by rw [add_sq, Complex.I_sq]; ring
  apply Subtype.ext
  change ((1 + Complex.I) * (a : ℂ)) ^ 2 = 2 * (π : ℂ) * Complex.I * (b : ℂ) ^ 2
  rw [h, mul_pow, hi, mul_pow, hp]
  ring

theorem sqrt_pi_not_mem {X : Type*} [Nonempty X] (S : CM.System tau X) :
    (Real.sqrt π : ℂ) ∉ P := by
  intro h
  have hs := rotate_sq (a := ⟨_, h⟩) (b := 1) (by simp)
  have hd := (integral_root_iff S (m := 1) (n := 2) (by decide)).mp
    ⟨_, by simpa using hs⟩
  exact (by decide : ¬ (2 : ℕ) ∣ 1) hd

/-- A statement entirely in complex numbers after the polynomial-action input. -/
theorem no_sqrt_pi_ratio {D I X : Type*} [CommRing D] [IsDomain D]
    (F : CM.Torus Numbers.k D I X tau) (x : X) (a b : P) (hb : b ≠ 0) :
    (a : ℂ) / (b : ℂ) ≠ (Real.sqrt π : ℂ) := by
  intro h
  have hs := rotate_sq ((div_eq_iff (show (b : ℂ) ≠ 0 from fun e => hb (Subtype.ext e))).mp h)
  let j := algebraMap P (FractionRing P)
  have hb' : j b ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective P _)).mpr hb
  have hd := (torus_fraction_root_iff F x 1 2).mp
    ⟨j (rotate a) / j b, by
      rw [div_pow, div_eq_iff (pow_ne_zero _ hb'), ← map_pow, hs, map_mul, map_pow, pow_one]⟩
  exact (by decide : ¬ (2 : ℕ) ∣ 1) hd

end PeriodFactor.Criterion
