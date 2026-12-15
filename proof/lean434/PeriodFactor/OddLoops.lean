import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Filtering translations by finite words

The two families need only have the prescribed action at the parameter 2.
The same word acts on all coordinates, retaining a nonzero response
precisely at the positive weights outside the selected finite set.
-/

noncomputable section
namespace PeriodFactor.OddLoops
variable {G : Type*} [Group G]

def Step (t : G → ℂ) (U : ℂˣ → G) (n : ℕ) (c : ℂ) (X : G → ℂ) : Prop :=
  ∀ (a : ℂˣ) g, X (U a * g) = X g + ((a : ℂ)^n - 1) * c * (t g)^n

def Scale (t : G → ℂ) (U : ℂˣ → G) : Prop :=
  ∀ (a : ℂˣ) g, t (U a * g) = (a : ℂ) * t g

def Stable (t : G → ℂ) (p : G) : Prop := ∀ g, t (p*g) = t g

def Moves (t : G → ℂ) (p : G) (m : ℕ) (z : ℂ) (X : G → ℂ) : Prop :=
  ∀ g, X (p*g) = X g + z * (t g)^m

def Acts (t : G → ℂ) (U V : ℂˣ → G) (p : G) (f : ℕ → ℂ) : Prop :=
  Stable t p ∧ ∀ (m : ℕ) (c d : ℂ) (X : G → ℂ),
    Step t U m c X → Step t V m d X → Moves t p m (f m * (c-d)) X

def response (S : Finset ℕ) (m : ℕ) : ℂ :=
  (2^m - 1) * ∏ r ∈ S, (2^m - 2^r : ℂ)

private theorem pow_two_inj {m n : ℕ} (h : (2 : ℂ)^m = 2^n) : m = n := by
  apply (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem response_zero (S : Finset ℕ) (m : ℕ) :
    response S m = 0 ↔ m = 0 ∨ m ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [response,Finset.prod_empty,mul_one,Finset.notMem_empty,or_false,sub_eq_zero]
    exact ⟨fun h => pow_two_inj (h.trans (pow_zero _).symm),fun h => by rw [h,pow_zero]⟩
  | @insert r S hr ih =>
    have e : response (insert r S) m = response S m * (2^m - 2^r : ℂ) := by
      rw [response,response,Finset.prod_insert hr]
      ring
    have ep : (2 : ℂ)^m = 2^r ↔ m = r := ⟨pow_two_inj,fun h => by rw [h]⟩
    rw [e,mul_eq_zero,ih,sub_eq_zero,ep,Finset.mem_insert]
    exact or_assoc.trans (or_congr_right or_comm)

variable {t : G → ℂ} {U V : ℂˣ → G} {p q : G} {m : ℕ} {X : G → ℂ} {z : ℂ}

theorem Stable.inv (hp : Stable t p) : Stable t p⁻¹ := by
  intro g
  simpa only [mul_inv_cancel_left] using (hp (p⁻¹*g)).symm

theorem Stable.mul (hp : Stable t p) (hq : Stable t q) : Stable t (p*q) := by
  intro g
  rw [mul_assoc,hp,hq]

theorem Stable.pow (hp : Stable t p) (n : ℕ) : Stable t (p^n) := by
  induction n with
  | zero => intro g; rw [pow_zero,one_mul]
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem Moves.inv_pow (hp : Stable t p) (hx : Moves t p m z X) (n : ℕ) :
    Moves t (p⁻¹^n) m (-(n : ℂ)*z) X := by
  have h (g : G) : X (p⁻¹*g) = X g - z * t g ^ m := by
    have e := hx (p⁻¹*g)
    rw [mul_inv_cancel_left,hp.inv] at e
    exact eq_sub_of_add_eq e.symm
  induction n with
  | zero => intro g; simp
  | succ n ih =>
    intro g
    rw [pow_succ',mul_assoc,h,ih,hp.inv.pow,Nat.cast_succ]
    ring

private def two : ℂˣ := Units.mk0 2 (by norm_num)


private theorem initial (hU : Scale t U) (hV : Scale t V) :
    Acts t U V ((V two)⁻¹ * U two) (response ∅) := by
  let a := (V two)⁻¹ * U two
  have e (g : G) : V two * (a*g) = U two * g := by
    rw [← mul_assoc,show V two * a = U two from mul_inv_cancel_left _ _]
  have ha : Stable t a := by
    intro g
    have he := congrArg t (e g)
    rw [hV,hU] at he
    exact mul_left_cancel₀ two.ne_zero he
  refine ⟨ha,?_⟩
  intro n c d Y hu hv g
  have he := congrArg Y (e g)
  rw [hv,hu,ha] at he
  change Y (a*g) + ((2 : ℂ)^n - 1) * d * t g^n = _ at he
  change Y (a*g) = _
  rw [eq_sub_of_add_eq he,response,Finset.prod_empty]
  change Y g + ((2 : ℂ)^n - 1) * c * t g^n - _ = _
  ring

private theorem filter_step {S : Finset ℕ} (hU : Scale t U) (hp : Acts t U V p (response S))
    {r : ℕ} (hr : r ∉ S) :
    Acts t U V (((U two)⁻¹ * p * U two) * (p⁻¹^(2^r : ℕ))) (response (insert r S)) := by
  let a := (U two)⁻¹ * p * U two
  let b := p⁻¹^(2^r : ℕ)
  have e (g : G) : U two * (a*g) = p*(U two*g) := by
    rw [← mul_assoc,show U two * a = p * U two by
      rw [show a = (U two)⁻¹ * p * U two from rfl,mul_assoc (U two)⁻¹,mul_inv_cancel_left],mul_assoc]
  have ha : Stable t a := by
    intro g
    have he := congrArg t (e g)
    rw [hU,hp.1,hU] at he
    exact mul_left_cancel₀ two.ne_zero he
  have hb : Stable t b := hp.1.inv.pow _
  refine ⟨ha.mul hb,?_⟩
  intro n c d Y hu hv g
  have h := hp.2 n c d Y hu hv
  have hy (x : G) : Y (a*x) = Y x + 2^n * (response S n * (c-d)) * t x^n := by
    have he := congrArg Y (e x)
    rw [hu,ha,h,hu,hU,mul_pow] at he
    rw [eq_sub_of_add_eq he]
    change Y x + ((2 : ℂ)^n - 1) * c * t x^n + response S n * (c-d) *
      (2^n * t x^n) - (2^n - 1) * c * t x^n = _
    ring
  change Y ((a*b)*g) = _
  rw [mul_assoc,hy,hb,show Y (b*g) = _ from h.inv_pow hp.1 (2^r) g,
      Nat.cast_pow,Nat.cast_ofNat,response,response,Finset.prod_insert hr]
  ring

theorem filter_words (hU : Scale t U) (hV : Scale t V) (S : Finset ℕ) :
    ∃ p, Acts t U V p (response S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,initial hU hV⟩
  | insert r S hr ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨_,filter_step hU hp hr⟩

theorem isolate (hU : Scale t U) (hV : Scale t V) (ht : t 1 ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ g, t g = t 1 ∧
      (∀ m : ℕ, 1 ≤ m → m < n → ∀ (c d : ℂ) (Y : G → ℂ),
        Step t U m c Y → Step t V m d Y → Y g = Y 1) ∧
      ∀ (c d : ℂ) (Y : G → ℂ), Step t U n c Y → Step t V n d Y → c ≠ d → Y g ≠ Y 1 := by
  obtain ⟨p,hp⟩ := filter_words hU hV (Finset.range n)
  refine ⟨p*1,hp.1 1,?_,?_⟩
  · intro m _ hm c d Y hu hv
    rw [hp.2 m c d Y hu hv 1,(response_zero _ _).mpr (Or.inr (Finset.mem_range.mpr hm))]
    ring
  · intro c d Y hu hv hcd
    have he : response (Finset.range n) n ≠ 0 := by
      rw [Ne,response_zero,Finset.mem_range]
      omega
    rw [hp.2 n c d Y hu hv 1]
    intro h
    apply mul_ne_zero (mul_ne_zero he (sub_ne_zero.mpr hcd)) (pow_ne_zero n ht)
    exact add_left_cancel (h.trans (add_zero _).symm)

end PeriodFactor.OddLoops
