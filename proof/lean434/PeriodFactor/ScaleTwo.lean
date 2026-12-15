import PeriodFactor.OddLoops
import PeriodFactor.CentralLoops
import PeriodFactor.OrbitDegree
import PeriodFactor.OrbitPair

/-!
# Extending the laws at 2 to all nonzero parameters

The polynomial through the successive doublings is unique. For the
central coordinate, subtracting a multiple of the product of the cubical
reading and the fifth power of the scale leaves a pure eighth-power
correction. Its coefficient is fixed by the value at 2.
-/

noncomputable section
namespace PeriodFactor.OddLoops
open OrbitDegree Polynomial

variable {I H : Type*} [Group H] {ν : I → ℂˣ → H} {i : I}
    {t X Z : H → ℂ} {c d y : ℂ} {m : ℕ}

private theorem interpolate {F : H → ℂ} (hF : Sliced ν F)
    (hpow : ∀ n : ℕ, ν i (twoUnit^n) = (ν i twoUnit)^n)
    (g : H) (p : Polynomial ℂ)
    (h : ∀ n : ℕ, F ((ν i twoUnit)^n * g) = p.eval ((2 : ℂ)^n)) (a : ℂˣ) :
    F (ν i a * g) = p.eval (a : ℂ) := by
  obtain ⟨q,hq⟩ := hF 1 g i
  simp only [one_mul] at hq
  have hi : Function.Injective (fun n : ℕ => (2 : ℂ)^n) := by
    intro u v e
    apply Nat.pow_right_injective (show 2 ≤ (2:ℕ) from le_rfl)
    apply Nat.cast_injective (R := ℂ)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using e
  have he : q = p := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    change q.eval ((2 : ℂ)^n) = p.eval ((2 : ℂ)^n)
    have hv : ((twoUnit^n : ℂˣ) : ℂ) = (2 : ℂ)^n := by simp [twoUnit]
    rw [← h n,← hpow,← hq,hv]
  rw [← hq,he]

theorem scale_of_two (hpow : ∀ n : ℕ, ν i (twoUnit^n) = (ν i twoUnit)^n)
    (ht : Sliced ν t) (h : ∀ g, t (ν i twoUnit * g) = 2 * t g) : Scale t (ν i) := by
  intro a g
  have iter (n : ℕ) : t ((ν i twoUnit)^n * g) = (2 : ℂ)^n * t g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,h,ih,pow_succ',mul_assoc]
  have ev (s : ℂ) : (Polynomial.X * C (t g)).eval s = s * t g := by
    rw [eval_mul,eval_X,eval_C]
  exact (interpolate ht hpow g _ (fun n => (iter n).trans (ev _).symm) a).trans (ev _)

theorem step_of_two (hU : Scale t (ν i))
    (hpow : ∀ n : ℕ, ν i (twoUnit^n) = (ν i twoUnit)^n)
    (hX : Sliced ν X)
    (hx : ∀ g, X (ν i twoUnit * g) = X g + ((2 : ℂ)^m - 1) * c * (t g)^m) :
    Step t (ν i) m c X := by
  have iter (n : ℕ) (g : H) : X ((ν i twoUnit)^n * g) =
      X g + (((2 : ℂ)^n)^m - 1) * c * (t g)^m := by
    induction n generalizing g with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,mul_assoc,ih,hx,hU,show (twoUnit : ℂ) = 2 from rfl,pow_succ,
        mul_pow,mul_pow]
      ring
  intro a g
  let p := C (X g) + (Polynomial.X^m - 1) * C c * C (t g)^m
  have ev (z : ℂ) : p.eval z = X g + (z^m - 1) * c * (t g)^m := by
    simp only [p,eval_add,eval_C,eval_mul,eval_sub,eval_pow,eval_X,eval_one]
  exact (interpolate hX hpow g p (fun n => (iter n g).trans (ev _).symm) a).trans (ev _)

/-- The central correction is uniquely interpolated without division by
the value of the scale at any point. -/
def central_coeff (c y d z : ℂ) : ℂ :=
  (z^8 - z^5) * c * y + (z^8 - 1) * ((d - 224*c*y) / 255)

set_option maxHeartbeats 700000 in
theorem central_explicit (hU : Scale t (ν i))
    (hpow : ∀ n : ℕ, ν i (twoUnit^n) = (ν i twoUnit)^n)
    (hZ : Sliced ν Z)
    (hx : ∀ g, X (ν i twoUnit * g) = X g + ((2 : ℂ)^3 - 1) * c * (t g)^3)
    (hz : ∀ g, Z (ν i twoUnit * g) =
      Z g + ((2 : ℂ)^5 - 1) * y * (t g)^5 * X g + d * (t g)^8)
    (a : ℂˣ) (g : H) :
    Z (ν i a * g) = Z g + ((a : ℂ)^5 - 1) * y * (t g)^5 * X g +
      central_coeff c y d (a : ℂ) * (t g)^8 := by
  have iter (n : ℕ) (x : H) : Z ((ν i twoUnit)^n * x) =
      Z x + (((2 : ℂ)^n)^5 - 1) * y * (t x)^5 * X x +
      central_coeff c y d ((2 : ℂ)^n) * (t x)^8 := by
    induction n generalizing x with
    | zero => simp [central_coeff]
    | succ n ih =>
      rw [pow_succ,mul_assoc,ih,hz,hx,hU,show (twoUnit : ℂ) = 2 from rfl,pow_succ]
      unfold central_coeff
      ring
  let z := (Polynomial.X : Polynomial ℂ)
  let q := (z^8 - z^5) * C c * C y + (z^8 - 1) * C ((d - 224*c*y) / 255)
  let p := C (Z g) + (z^5 - 1) * C y * C (t g)^5 * C (X g) + q * C (t g)^8
  have ev (s : ℂ) : p.eval s = Z g + (s^5 - 1) * y * (t g)^5 * X g +
      central_coeff c y d s * (t g)^8 := by
    simp only [p,q,z,central_coeff,eval_add,eval_C,eval_mul,eval_sub,eval_pow,eval_X,eval_one]
  exact (interpolate hZ hpow g p (fun n => (iter n g).trans (ev _).symm) a).trans (ev _)

theorem central_of_two (hU : Scale t (ν i))
    (hpow : ∀ n : ℕ, ν i (twoUnit^n) = (ν i twoUnit)^n)
    (hZ : Sliced ν Z) (hx : Step t (ν i) 3 c X)
    (hz : ∃ d : ℂ, ∀ g, Z (ν i twoUnit * g) =
      Z g + ((2 : ℂ)^5 - 1) * y * (t g)^5 * X g + d * (t g)^8) :
    Central t (ν i) X Z y := by
  obtain ⟨d,hd⟩ := hz
  intro a
  exact ⟨central_coeff c y d (a : ℂ),
    central_explicit (c := c) hU hpow hZ (hx twoUnit) hd a⟩

end PeriodFactor.OddLoops
