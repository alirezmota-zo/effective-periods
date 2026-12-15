import PeriodFactor.Divisor
import PeriodFactor.Factors
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Recover the CM divisor system from polynomial actions

The additive families force factors of τ-powers into the fixed space. The
positive gradings force these factors to have a single weight at every index.
A finite sum with this property reduces to one term, by repeatedly projecting
to the indicated coefficient. No independence assertion is needed for the
spanning set, and the various gradings need not commute.

The inputs below involve no divisibility assumptions. In an arithmetic
application one must construct these actions, the type representatives and
the fixed-space spanning result.
-/

namespace PeriodFactor.CM
open Polynomial
variable {A : Type*} [CommRing A]

/-- A finite spanning assertion for fixed elements, with positive gradings
that may take values in a larger coefficient domain. -/
structure Torus (k D I X : Type*) [Field k] [CommRing D] [Algebra k A] (τ : A) where
  c : X → X
  invol : Function.Involutive c
  e : X → Bool
  orient : ∀ x, e (c x) = !(e x)
  ok : (X → ℕ) → Prop
  const_ok : ∀ m, ok (fun _ => m)
  add_ok : ∀ {n f}, ok n → ok f → ok (fun x => n x + f x)
  sub_ok : ∀ {n f}, ok n → ok f → ok (fun x => n x - f x)
  layer_ok : ∀ {n}, ok n → ∀ j, ok (layer c e n j)
  μ : (X → ℕ) → A
  zero : μ (fun _ => 0) = 1
  tate : Associated τ (μ (fun _ => 1))
  nz : ∀ {w n}, ok n → Weight c w n → μ n ≠ 0
  mul : ∀ {i j n f}, ok n → Weight c i n → ok f → Weight c j f →
    Associated (μ n * μ f) (μ (fun x => n x + f x))
  U : I → A →+* Polynomial A
  at_zero : ∀ i a, (U i a).eval 0 = a
  fix_tate : ∀ i, U i τ = C τ
  fixed_span : ∀ a, (∀ i, U i a = C a) →
    ∃ (s : Finset (X → ℕ)) (u : (X → ℕ) → kˣ),
      (∀ n ∈ s, ok n ∧ ∃ w, Weight c w n) ∧
      a = ∑ n ∈ s, algebraMap k A ↑(u n) * μ n
  ι : A →+* D
  embedding : Function.Injective ι
  T : X → A →+* Polynomial D
  at_one : ∀ x a, (T x a).eval 1 = ι a
  scale : ∀ {w n}, ok n → Weight c w n →
    ∀ x, T x (μ n) = monomial (n x) (ι (μ n))

namespace Torus
variable {D k I X : Type*} [CommRing D] [IsDomain D] [Field k] [Algebra k A]
  {τ : A} (F : Torus k D I X τ)
  {a b : A} {w i j m : ℕ} {n f : X → ℕ}

/-- A factor of a nonzero single-term polynomial is itself single-term. -/
theorem factor_monomial {p q : Polynomial D} {r : D} (hr : r ≠ 0)
    (hpq : p * q = monomial m r) :
    p = monomial p.natDegree (p.eval 1) := by
  have h : p*q ≠ 0 := by
    rw [hpq]
    intro he
    have hc := congrArg (fun z : Polynomial D => z.coeff m) he
    exact hr (by simpa using hc)
  have hp := left_ne_zero_of_mul h
  have hq := right_ne_zero_of_mul h
  have hhi := congrArg natDegree hpq
  have hlo := congrArg natTrailingDegree hpq
  rw [natDegree_mul hp hq, natDegree_monomial_eq m hr] at hhi
  rw [natTrailingDegree_mul hp hq, natTrailingDegree_monomial hr] at hlo
  have e : p.natTrailingDegree = p.natDegree := by
    have := p.natTrailingDegree_le_natDegree
    have := q.natTrailingDegree_le_natDegree
    omega
  have ep : p = monomial p.natDegree (p.coeff p.natDegree) := by
    ext l
    rw [coeff_monomial]
    rcases lt_trichotomy l p.natDegree with hl | hl | hl
    · rw [if_neg hl.ne', coeff_eq_zero_of_lt_natTrailingDegree (hl.trans_eq e.symm)]
    · rw [hl,if_pos rfl]
    · rw [if_neg hl.ne, coeff_eq_zero_of_natDegree_lt hl]
  have h1 := congrArg (eval 1) ep
  rw [eval_monomial,one_pow,mul_one] at h1
  rw [h1]
  exact ep

/-- Units have degree zero in every positive grading. -/
theorem unit_constant (x : X) (hu : IsUnit a) : F.T x a = C (F.ι a) := by
  have h := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit (hu.map (F.T x)))
  have h1 := F.at_one x a
  rw [h,eval_C] at h1
  exact h.trans (congrArg C h1)

theorem scale_assoc (hn : F.ok n) (hw : Weight F.c w n)
    (ha : Associated a (F.μ n)) (x : X) :
    F.T x a = monomial (n x) (F.ι a) := by
  obtain ⟨u,hu⟩ := ha.symm
  rw [← hu,map_mul,F.scale hn hw x,F.unit_constant x u.isUnit,monomial_mul_C,map_mul F.ι]

theorem injective (hn : F.ok n) (hw : Weight F.c i n)
    (hf : F.ok f) (hv : Weight F.c j f) (ha : Associated (F.μ n) (F.μ f)) :
    n = f := by
  funext x
  have eq := F.scale_assoc hf hv ha x
  rw [F.scale hn hw x] at eq
  have hz := (map_ne_zero_iff F.ι F.embedding).mpr (F.nz hn hw)
  have h := congrArg natDegree eq
  rw [natDegree_monomial_eq _ hz, natDegree_monomial_eq _ hz] at h
  exact h

omit [IsDomain D] in
include F in
theorem tau_ne_zero : τ ≠ 0 :=
  F.tate.ne_zero_iff.mpr (F.nz (F.const_ok 1) (w := 2) (fun _ => rfl))

/-- On each index the divisor is concentrated at a single degree. -/
theorem homogeneous (hd : a ∣ τ^m) (x : X) :
    F.T x a = monomial (F.T x a).natDegree (F.ι a) := by
  obtain ⟨b,hb⟩ := hd
  have h : F.T x a * F.T x b = monomial m (F.ι τ ^ m) := by
    rw [← map_mul,← hb,map_pow,F.scale_assoc (F.const_ok 1) (w := 2)
      (fun _ => rfl) F.tate x,monomial_pow,one_mul]
  have hz := (map_ne_zero_iff F.ι F.embedding).mpr F.tau_ne_zero
  rw [← F.at_one x a]
  exact factor_monomial (pow_ne_zero m hz) h

/-- Slice a finite sum to one specified degree using the corresponding action. -/
private theorem slice (x : X) (d : ℕ)
    (hh : F.T x a = monomial d (F.ι a))
    (s : Finset (X → ℕ)) (u : (X → ℕ) → kˣ)
    (hs : ∀ n ∈ s, F.ok n ∧ ∃ w, Weight F.c w n)
    (he : a = ∑ n ∈ s, algebraMap k A ↑(u n) * F.μ n) :
    a = ∑ n ∈ s with n x = d, algebraMap k A ↑(u n) * F.μ n := by
  apply F.embedding
  have h : F.ι a = (F.T x a).coeff d := by rw [hh,coeff_monomial,if_pos rfl]
  rw [h,he,map_sum,finset_sum_coeff,Finset.sum_filter,map_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  obtain ⟨ho,w,hw⟩ := hs n hn
  have hu : IsUnit (algebraMap k A ↑(u n)) := (u n).isUnit.map (algebraMap k A)
  have ha := associated_unit_mul_left (F.μ n) _ hu
  rw [F.scale_assoc ho hw ha x,coeff_monomial]
  split <;> simp

/-- With only finitely many summands, repeated slicing leaves a single label. -/
theorem single_label (hz : a ≠ 0) (hd : a ∣ τ^m)
    (hfix : ∀ i, F.U i a = C a) :
    ∃ (w : ℕ) (n : X → ℕ) (u : kˣ), F.ok n ∧ Weight F.c w n ∧
      a = algebraMap k A ↑u * F.μ n := by
  classical
  obtain ⟨s,u,hs,he⟩ := F.fixed_span a hfix
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let d : X → ℕ := fun x => (F.T x a).natDegree
    by_cases h : ∀ n ∈ s, n = d
    · obtain ⟨n,hn⟩ := Finset.nonempty_of_ne_empty (s := s) (by
        intro e
        rw [e,Finset.sum_empty] at he
        exact hz he)
      obtain ⟨ho,w,hw⟩ := hs n hn
      refine ⟨w,n,u n,ho,hw,he.trans ?_⟩
      apply Finset.sum_eq_single_of_mem n hn
      intro f hf hne
      exact (hne ((h f hf).trans (h n hn).symm)).elim
    · push Not at h
      obtain ⟨n,hn,he'⟩ := h
      obtain ⟨x,hx⟩ := Function.ne_iff.mp he'
      exact ih (s.filter fun f => f x = d x) (Finset.filter_ssubset.mpr ⟨n,hn,hx⟩)
        (fun f hf => hs f (Finset.mem_filter.mp hf).1)
        (F.slice x (d x) (F.homogeneous hd x) s u hs he)

variable [IsDomain A]

/-- Recovery of the arithmetic scalar and label from actions alone. -/
theorem scalar_label (hd : a ∣ τ^m) :
    ∃ (w : ℕ) (n : X → ℕ) (u : kˣ), F.ok n ∧ Weight F.c w n ∧
      a = algebraMap k A ↑u * F.μ n := by
  obtain ⟨b,hb⟩ := hd
  have hz : a*b ≠ 0 := hb ▸ pow_ne_zero m F.tau_ne_zero
  apply F.single_label (left_ne_zero_of_mul hz) (m := m) ⟨b,hb⟩
  intro i
  have hf : F.U i (a*b) = C (a*b) := by
    rw [← hb,map_pow,F.fix_tate,map_pow]
  exact (PeriodFactor.Factors.orbit_constant (F.U i) (F.at_zero i) hz hf).1

/-- The CM system is a conclusion. Its input in this construction is a span
statement for the fixed space and positive polynomial gradings. -/
def system : System τ X where
  c := F.c
  invol := F.invol
  e := F.e
  orient := F.orient
  ok := F.ok
  const_ok := F.const_ok
  add_ok := F.add_ok
  sub_ok := F.sub_ok
  layer_ok := F.layer_ok
  μ := F.μ
  zero := Associated.of_eq F.zero
  tate := F.tate
  mul := F.mul
  inj := F.injective
  cover := by
    intro a m hd
    obtain ⟨w,n,u,hn,hw,he⟩ := F.scalar_label hd
    refine ⟨w,n,hn,hw,?_⟩
    rw [he]
    exact associated_unit_mul_left _ _ (u.isUnit.map (algebraMap k A))

include F in
theorem units_iff {x : A} : IsUnit x ↔ ∃ u : kˣ, x = algebraMap k A ↑u := by
  constructor
  · intro hu
    obtain ⟨w,n,u,hn,hw,he⟩ := F.scalar_label (show x ∣ τ^0 from hu.dvd)
    have h : Associated (F.μ n) 1 := by
      rw [he] at hu
      exact associated_one_iff_isUnit.mpr (isUnit_of_mul_isUnit_right hu)
    rw [← F.zero] at h
    have h0 := F.injective hn hw (F.const_ok 0) (j := 0) (fun _ => rfl) h
    exact ⟨u,by rw [he,h0,F.zero,mul_one]⟩
  · rintro ⟨u,rfl⟩
    exact u.isUnit.map (algebraMap k A)

/-- Exact bounded classification with units explicitly in the ground field. -/
theorem classify {x : A} :
    x ∣ τ^m ↔ ∃ (w : ℕ) (n : X → ℕ) (u : kˣ), F.ok n ∧ Weight F.c w n ∧
      (∀ t, n t ≤ m) ∧ x = algebraMap k A ↑u * F.μ n := by
  constructor
  · intro hd
    obtain ⟨w,n,hn,hw,hle,ha⟩ := F.system.dvd_iff.mp hd
    obtain ⟨v,hv⟩ := ha.symm
    obtain ⟨u,hu⟩ := F.units_iff.mp v.isUnit
    refine ⟨w,n,u,hn,hw,hle,?_⟩
    change F.μ n * ↑v = x at hv
    rw [← hv,hu,mul_comm]
  · rintro ⟨w,n,u,hn,hw,hle,he⟩
    refine F.system.dvd_iff.mpr ⟨w,n,hn,hw,hle,?_⟩
    rw [he]
    exact associated_unit_mul_left _ _ (u.isUnit.map (algebraMap k A))

end Torus
end PeriodFactor.CM
