import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.RingTheory.Ideal.Prime

/-!
# CM type indicators and the Tate monomial

The assumptions refer to functions on a set with conjugation. A transversal picks
one point in each conjugate pair. An effective exponent of weight w is an
ℕ-valued function whose two values on every such pair sum to w. An exponent
of weight one is precisely the indicator of a CM type.

No identification of a numerical period algebra with a monoid algebra is
assumed or proved here. The ideal argument below even allows a monomial
representation with relations.
-/

namespace PeriodFactor.CM

variable {X : Type*} {c : X → X} {n f : X → ℕ} {w N : ℕ}

/-- Constant conjugate sum, with nonnegativity built into the codomain. -/
def Weight (c : X → X) (w : ℕ) (n : X → ℕ) : Prop :=
  ∀ x, n x + n (c x) = w

/-- In the j-th layer take the chosen side on its first n slots.
On the other side take exactly the complementary slots. -/
def layer (c : X → X) (e : X → Bool) (n : X → ℕ) (j : ℕ) (x : X) : ℕ :=
  if e x then (if j < n x then 1 else 0)
  else (if j < n (c x) then 0 else 1)

theorem layer_is_type (hc : Function.Involutive c) {e : X → Bool}
    (he : ∀ x, e (c x) = !(e x)) (n : X → ℕ) (j : ℕ) :
    Weight c 1 (layer c e n j) := by
  intro x
  unfold layer
  rw [he x, hc x]
  cases e x <;> simp <;> split <;> simp

private theorem count_slots (a w : ℕ) :
    (∑ j ∈ Finset.range w, if j < a then 1 else 0 : ℕ) = min a w ∧
    (∑ j ∈ Finset.range w, if j < a then 0 else 1 : ℕ) = w - a := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2]
    by_cases h : w < a <;> simp only [h, if_true, if_false] <;> omega

/-- The layers of an exponent add back to the given function. -/
theorem sum_layers (hw : Weight c w n) (e : X → Bool) (x : X) :
    (∑ j ∈ Finset.range w, layer c e n j x) = n x := by
  have h := hw x
  cases hx : e x with
  | true =>
    simp only [layer, hx, if_true]
    rw [(count_slots (n x) w).1]
    omega
  | false =>
    simp only [layer, hx, Bool.false_eq_true, if_false]
    rw [(count_slots (n (c x)) w).2]
    omega

/-- Decompose an effective exponent into exactly w CM-type indicators. -/
theorem decompose (hc : Function.Involutive c) {e : X → Bool}
    (he : ∀ x, e (c x) = !(e x)) (hw : Weight c w n) :
    ∃ t : ℕ → X → ℕ, (∀ j, Weight c 1 (t j)) ∧
      ∀ x, (∑ j ∈ Finset.range w, t j x) = n x :=
  ⟨layer c e n, layer_is_type hc he n, sum_layers hw e⟩

theorem weight_complement (hw : Weight c w n) (hN : ∀ x, n x ≤ N) :
    Weight c (2 * N - w) (fun x => N - n x) := by
  intro x
  have h := hw x
  have h₁ := hN x
  have h₂ := hN (c x)
  dsimp
  omega

/-- A divisor of the N-th Tate monomial and its complementary exponent
split into lists of type indicators of lengths w and 2N-w. -/
theorem decompose_complement (hc : Function.Involutive c) {e : X → Bool}
    (he : ∀ x, e (c x) = !(e x)) (hw : Weight c w n) (hN : ∀ x, n x ≤ N) :
    ∃ t u : ℕ → X → ℕ, (∀ j, Weight c 1 (t j) ∧ Weight c 1 (u j)) ∧
      ∀ x, (∑ j ∈ Finset.range w, t j x) = n x ∧
        (∑ j ∈ Finset.range (2 * N - w), u j x) = N - n x ∧
        (∑ j ∈ Finset.range w, t j x) + (∑ j ∈ Finset.range (2 * N - w), u j x) = N := by
  obtain ⟨t, ht, hs⟩ := decompose hc he hw
  obtain ⟨u, hu, hr⟩ := decompose hc he (weight_complement hw hN)
  refine ⟨t, u, fun j => ⟨ht j, hu j⟩, fun x => ⟨hs x, hr x, ?_⟩⟩
  rw [hs x, hr x]
  exact Nat.add_sub_of_le (hN x)

/-- Additive irreducibility in the monoid of effective balanced exponents. -/
def Atom (c : X → X) (n : X → ℕ) : Prop :=
  n ≠ (fun _ => 0) ∧ ∀ (i j : ℕ) (a b : X → ℕ), Weight c i a → Weight c j b →
    (∀ x, n x = a x + b x) → a = (fun _ => 0) ∨ b = (fun _ => 0)

/-- The sum of the weights of any two factors is the weight of their product. -/
theorem weight_unique_sum [Nonempty X] (hw : Weight c w n)
    {i j : ℕ} {a b : X → ℕ} (ha : Weight c i a) (hb : Weight c j b)
    (h : ∀ x, n x = a x + b x) : w = i + j := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hw' := hw x
  have ha' := ha x
  have hb' := hb x
  rw [h x, h (c x)] at hw'
  omega

private theorem eq_zero_of_weight_zero (hw : Weight c 0 n) : n = fun _ => 0 := by
  funext x
  have := hw x
  change n x = 0
  omega

/-- Irreducibility is exactly the indicator condition. -/
theorem atom_iff_weight_one [Nonempty X] (hc : Function.Involutive c)
    {e : X → Bool} (he : ∀ x, e (c x) = !(e x)) (hw : Weight c w n) :
    Atom c n ↔ w = 1 := by
  constructor
  · rintro ⟨hne, hatom⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hne (eq_zero_of_weight_zero hw)
    let a := layer c e n 0
    have ha : Weight c 1 a := layer_is_type hc he n 0
    have hal (x : X) : a x ≤ n x := by
      have hn := hw x
      dsimp only [a, layer]
      split <;> split <;> omega
    let b := fun x => n x - a x
    have hb : Weight c (w - 1) b := by
      intro x
      have ha' := ha x
      have hw' := hw x
      have h1 := hal x
      have h2 := hal (c x)
      dsimp only [b]
      omega
    have h (x : X) : n x = a x + b x := (Nat.add_sub_of_le (hal x)).symm
    obtain ⟨x⟩ := ‹Nonempty X›
    rcases hatom 1 (w-1) a b ha hb h with hzero | hzero
    · have h1 := ha x
      rw [hzero] at h1
      contradiction
    · have h2 := hb x
      rw [hzero] at h2
      change 0 + 0 = w - 1 at h2
      omega
  · intro hw1
    refine ⟨?_, ?_⟩
    · intro hn
      obtain ⟨x⟩ := ‹Nonempty X›
      have hx := hw x
      rw [hn, hw1] at hx
      contradiction
    · intro i j a b ha hb h
      have hij := weight_unique_sum hw ha hb h
      rcases show i = 0 ∨ j = 0 by omega with hi | hj
      · subst i
        exact Or.inl (eq_zero_of_weight_zero ha)
      · subst j
        exact Or.inr (eq_zero_of_weight_zero hb)

section Monomials
variable {A : Type*} [CommRing A] (m : (X → ℕ) → A)
    (hm : ∀ {i j : ℕ} {a b : X → ℕ}, Weight c i a → Weight c j b →
      m (fun x => a x + b x) = m a * m b)

include hm in
/-- Multiplying a finite list of indicators corresponds to adding their exponents. -/
theorem monomial_sum (hone : m (fun _ => 0) = 1) (t : ℕ → X → ℕ)
    (ht : ∀ j, Weight c 1 (t j)) (r : ℕ) :
    Weight c r (fun x => ∑ j ∈ Finset.range r, t j x) ∧
    m (fun x => ∑ j ∈ Finset.range r, t j x) = ∏ j ∈ Finset.range r, m (t j) := by
  induction r with
  | zero => exact ⟨by intro x; simp, by simpa using hone⟩
  | succ r ih =>
    constructor
    · intro x
      have hx := ih.1 x
      dsimp only at hx
      have htx := ht r x
      simp only [Finset.sum_range_succ]
      omega
    · simp only [Finset.sum_range_succ, Finset.prod_range_succ]
      rw [hm ih.1 (ht r), ih.2]

include hm in
/-- Any monomial of weight w is a product of w type monomials. -/
theorem monomial_factorization (hone : m (fun _ => 0) = 1)
    (hc : Function.Involutive c) {e : X → Bool}
    (he : ∀ x, e (c x) = !(e x)) (hw : Weight c w n) :
    ∃ t : ℕ → X → ℕ, (∀ j, Weight c 1 (t j)) ∧
       m n = ∏ j ∈ Finset.range w, m (t j) := by
  obtain ⟨t, ht, hs⟩ := decompose hc he hw
  exact ⟨t, ht, (congrArg m (funext hs)).symm.trans (monomial_sum m hm hone t ht w).2⟩

include hm in
/-- A strictly positive balanced exponent is divisible by the all-ones
exponent, with a nonnegative balanced quotient. -/
theorem tate_dvd (hw : Weight c w n) (hp : ∀ x, 0 < n x) :
    m (fun _ => 1) ∣ m n := by
  have hq : Weight c (w - 2) (fun x => n x - 1) := by
    intro x
    have h := hw x
    have h₁ := hp x
    have h₂ := hp (c x)
    dsimp
    omega
  have ht : Weight c 2 (fun _ => 1) := fun _ => rfl
  refine ⟨m (fun x => n x - 1), ?_⟩
  rw [← hm ht hq]
  exact congrArg m (funext fun x => by have := hp x; omega)

include hm in
/-- Every prime containing the Tate monomial contains all monomials
positive at some common coordinate. The index set is finite here. -/
theorem finite_common_zero [Fintype X] (hone : m (fun _ => 0) = 1)
    {P : Ideal A} (hP : P.IsPrime) (hτ : m (fun _ => 1) ∈ P) :
    ∃ x, ∀ (i : ℕ) (a : X → ℕ), Weight c i a → m a ∉ P → a x = 0 := by
  classical
  by_contra h
  push Not at h
  have collect (s : Finset X) : ∃ (i : ℕ) (a : X → ℕ),
      Weight c i a ∧ m a ∉ P ∧ ∀ x ∈ s, 0 < a x := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, fun _ => 0, fun _ => rfl, ?_, by simp⟩
      rw [hone]
      exact hP.one_notMem
    | @insert x s _ ih =>
      obtain ⟨i, a, ha, hpa, hax⟩ := h x
      obtain ⟨j, b, hb, hpb, hs⟩ := ih
      refine ⟨i+j, fun y => a y + b y, ?_, ?_, ?_⟩
      · intro y
        have hay := ha y
        have hby := hb y
        dsimp
        omega
      · rw [hm ha hb]
        exact hP.mul_notMem hpa hpb
      · intro y hy
        change 0 < a y + b y
        rcases Finset.mem_insert.mp hy with rfl | hy
        · omega
        · have := hs y hy
          omega
  obtain ⟨i, a, ha, hpa, hs⟩ := collect Finset.univ
  obtain ⟨q, hq⟩ := tate_dvd m hm ha (fun y => hs y (Finset.mem_univ _))
  apply hpa
  rw [hq, mul_comm]
  exact P.mul_mem_left _ hτ

end Monomials
end PeriodFactor.CM
