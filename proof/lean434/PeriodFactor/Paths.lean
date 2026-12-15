import PeriodFactor.Torus
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Detecting divisors using only individual polynomial paths

The fixed subspace need not admit simultaneous projections, a spanning
description or even an action of the gradings. Every divisor of a power
already lies on a single ray. Tests for weights are only made on rays.
-/
noncomputable section
namespace PeriodFactor.CM
open Polynomial
variable {A k D I X : Type*} [CommRing A] [Field k] [Algebra k A] [CommRing D]

def FixedBy (U : I → A →+* Polynomial A) (a : A) : Prop :=
  ∀ i, U i a = C a

def EigenAt (ι : A →+* D) (T : X → A →+* Polynomial D) (a : A) (x : X) (d : ℕ) : Prop :=
  T x a = monomial d (ι a)

/-- A rational function unchanged by all the indicated curves is scalar.
This asks for no description of the fixed subspace of the U family. -/
def RatioTest (k : Type*) [Field k] [Algebra k A] (ι : A →+* D)
    (U : I → A →+* Polynomial A) (T : X → A →+* Polynomial D) : Prop :=
  ∀ a b, a ≠ 0 → b ≠ 0 →
    (∀ i, U i a * C b = U i b * C a) →
    (∀ x, T x a * C (ι b) = T x b * C (ι a)) →
    ∃ u : k, a = algebraMap k A u * b

structure Paths (k D I X : Type*) [Field k] [CommRing D] [Algebra k A] (τ : A) where
  c : X → X
  invol : Function.Involutive c
  e : X → Bool
  orient : ∀ x, e (c x) = !(e x)
  ok : (X → ℕ) → Prop
  const_ok : ∀ m, ok (fun _ => m)
  add_ok : ∀ {n f}, ok n → ok f → ok (fun x => n x + f x)
  sub_ok : ∀ {n f}, ok n → ok f → ok (fun x => n x - f x)
  layer_ok : ∀ {n}, ok n → ∀ j, ok (layer c e n j)
  U : I → A →+* Polynomial A
  at_zero : ∀ i a, (U i a).eval 0 = a
  fix_tate : FixedBy U τ
  ι : A →+* D
  embedding : Function.Injective ι
  T : X → A →+* Polynomial D
  at_one : ∀ x a, (T x a).eval 1 = ι a
  nz_tau : τ ≠ 0
  scale_tau : ∀ x, EigenAt ι T τ x 1
  types : ∀ n, ok n → Weight c 1 n →
    ∃ a, a ≠ 0 ∧ FixedBy U a ∧ ∀ x, EigenAt ι T a x (n x)
  separate : RatioTest k ι U T
  finite_degrees : ∀ {a}, FixedBy U a → (∀ x, ∃ d, EigenAt ι T a x d) →
    ok (fun x => (T x a).natDegree)
  paired : ∀ {a}, FixedBy U a → (∀ x, ∃ d, EigenAt ι T a x d) → ∀ x y,
    (derivative (T x a)).eval 1 + (derivative (T (c x) a)).eval 1 =
    (derivative (T y a)).eval 1 + (derivative (T (c y) a)).eval 1

namespace Paths
variable {τ : A} (F : Paths k D I X τ) {n f : X → ℕ} {a b : A} {w : ℕ}

def Ray (n : X → ℕ) (a : A) : Prop :=
  a ≠ 0 ∧ FixedBy F.U a ∧ ∀ x, EigenAt F.ι F.T a x (n x)

theorem proportional (ha : F.Ray n a) (hb : F.Ray n b) :
    ∃ u : kˣ, a = algebraMap k A ↑u * b := by
  have hU (i : I) : F.U i a * C b = F.U i b * C a := by
    rw [ha.2.1 i,hb.2.1 i,mul_comm]
  have hT (x : X) : F.T x a * C (F.ι b) = F.T x b * C (F.ι a) := by
    rw [show F.T x a = _ from ha.2.2 x,show F.T x b = _ from hb.2.2 x,
        monomial_mul_C,monomial_mul_C,mul_comm]
  obtain ⟨u,hu⟩ := F.separate _ _ ha.1 hb.1 hU hT
  have h : u ≠ 0 := by
    intro hz
    exact ha.1 (by rw [hu,hz,map_zero,zero_mul])
  exact ⟨Units.mk0 u h,hu⟩

theorem associated (ha : F.Ray n a) (hb : F.Ray n b) : Associated a b := by
  obtain ⟨u,hu⟩ := F.proportional ha hb
  rw [hu]
  exact associated_unit_mul_left _ _ (u.isUnit.map _)

variable [IsDomain A]

theorem ray_mul (ha : F.Ray n a) (hb : F.Ray f b) :
    F.Ray (fun x => n x + f x) (a*b) := by
  refine ⟨mul_ne_zero ha.1 hb.1,?_,?_⟩
  · intro i
    rw [map_mul,ha.2.1 i,hb.2.1 i,map_mul]
  · intro x
    unfold EigenAt
    rw [map_mul,show F.T x a = _ from ha.2.2 x,show F.T x b = _ from hb.2.2 x,
        monomial_mul_monomial,map_mul F.ι]

theorem one_ray : F.Ray (fun _ => 0) 1 := by
  refine ⟨one_ne_zero,fun i => by simp,fun x => ?_⟩
  simp [EigenAt,monomial_zero_left]

/-- Produce every balanced weight from the type witnesses alone. -/
theorem realize (ho : F.ok n) (hw : Weight F.c w n) : ∃ a, F.Ray n a := by
  induction w generalizing n with
  | zero =>
    have h : n = fun _ => 0 := by
      funext x
      have := hw x
      change n x = 0
      omega
    exact ⟨1,h.symm ▸ F.one_ray⟩
  | succ w ih =>
    let l := layer F.c F.e n 0
    have hl : Weight F.c 1 l := layer_is_type F.invol F.orient n 0
    have le (x : X) : l x ≤ n x := by
      have := hw x
      dsimp only [l,layer]
      split <;> split <;> omega
    have hr : Weight F.c w (fun x => n x - l x) := by
      intro x
      have := hl x
      have := hw x
      have h := le x
      have h' := le (F.c x)
      dsimp only
      omega
    have hc : F.ok l := F.layer_ok ho 0
    obtain ⟨u,hu⟩ := F.types l hc hl
    obtain ⟨v,hv⟩ := ih (F.sub_ok ho hc) hr
    have he : (fun x => l x + (n x - l x)) = n :=
      funext fun x => Nat.add_sub_of_le (le x)
    exact ⟨u*v,he ▸ F.ray_mul (show F.Ray l u from hu) hv⟩

def valid (n : X → ℕ) : Prop := F.ok n ∧ ∃ w, Weight F.c w n

open scoped Classical in
def μ (n : X → ℕ) : A :=
  if h : F.valid n then
    if n = fun _ => 0 then 1 else (F.realize h.1 h.2.choose_spec).choose
  else 0

theorem zero_label : F.μ (fun _ => 0) = 1 := by
  have hz : F.valid (fun _ => 0) := ⟨F.const_ok 0,0,fun _ => rfl⟩
  simp [μ,hz]

theorem ray_μ (ho : F.ok n) (hw : Weight F.c w n) : F.Ray n (F.μ n) := by
  have hv : F.valid n := ⟨ho,w,hw⟩
  by_cases he : n = fun _ => 0
  · rw [he,F.zero_label]
    exact F.one_ray
  · rw [μ, dif_pos hv,if_neg he]
    exact (F.realize hv.1 hv.2.choose_spec).choose_spec

theorem tate : Associated τ (F.μ (fun _ => 1)) :=
  F.associated ⟨F.nz_tau,F.fix_tate,F.scale_tau⟩
    (F.ray_μ (F.const_ok 1) (w := 2) (fun _ => rfl))

theorem multiply {i j : ℕ} (hn : F.ok n) (hw : Weight F.c i n)
    (hf : F.ok f) (hv : Weight F.c j f) :
    Associated (F.μ n * F.μ f) (F.μ (fun x => n x + f x)) := by
  have h : Weight F.c (i+j) (fun x => n x + f x) := by
    intro x
    have := hw x
    have := hv x
    dsimp only
    omega
  exact F.associated (F.ray_mul (F.ray_μ hn hw) (F.ray_μ hf hv))
    (F.ray_μ (F.add_ok hn hf) h)

variable [IsDomain D] [CharZero D] [Nonempty X]

omit [IsDomain A] in
theorem balance (ha : F.Ray n a) : ∃ w, Weight F.c w n := by
  obtain ⟨y⟩ := ‹Nonempty X›
  have hz := (map_ne_zero_iff _ F.embedding).mpr ha.1
  refine ⟨n y + n (F.c y),fun x => ?_⟩
  have h := F.paired ha.2.1 (fun z => ⟨n z, ha.2.2 z⟩) x y
  simp only [show ∀ z, F.T z a = monomial (n z) (F.ι a) from ha.2.2,
    derivative_monomial,eval_monomial,one_pow,mul_one,← mul_add,← Nat.cast_add] at h
  exact Nat.cast_injective (R := D) (mul_left_cancel₀ hz h)


end Paths
end PeriodFactor.CM
