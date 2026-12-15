import PeriodFactor.TateWeights

/-!
# Quadratic relations suffice for CM labels

At one side of each conjugate pair, the first layer of a sum selects a
point whenever at least one summand selects it. The opposite side is
then forced. This gives a first factor depending only on the total count.
-/

noncomputable section
namespace PeriodFactor.Numbers.CMPairs
open Galois

abbrev Kind := {n : Γ → ℕ // Galois.ok n ∧ CM.Weight Galois.c 1 n}

def count (xs : List Kind) (γ : Γ) : ℕ :=
  (xs.map fun x => x.val γ).sum

@[simp] theorem count_nil (γ : Γ) : count [] γ = 0 := rfl

@[simp] theorem count_cons (a : Kind) (xs : List Kind) (γ : Γ) :
    count (a :: xs) γ = a.val γ + count xs γ := by simp [count]

@[simp] theorem count_append (xs ys : List Kind) (γ : Γ) :
    count (xs ++ ys) γ = count xs γ + count ys γ := by simp [count]

theorem count_ok (xs : List Kind) : Galois.ok (count xs) := by
  induction xs with
  | nil => exact const_ok 0
  | cons a xs ih =>
    rw [show count (a :: xs) = fun γ => a.val γ + count xs γ from funext (count_cons a xs)]
    exact add_ok a.prop.1 ih

theorem count_weight (xs : List Kind) : CM.Weight Galois.c xs.length (count xs) := by
  intro γ
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have := a.prop.2 γ
    rw [count_cons,count_cons,List.length_cons]
    omega

theorem length_eq {xs ys : List Kind} (h : count xs = count ys) : xs.length = ys.length := by
  rw [← count_weight xs inclusion,← count_weight ys inclusion,h]

private def splitKind (a b : Kind) (j : ℕ) : Kind :=
  ⟨CM.layer c e (fun γ => a.val γ + b.val γ) j,
    layer_ok (add_ok a.prop.1 b.prop.1) j, CM.layer_is_type invol orient _ j⟩

private theorem split_sum (a b : Kind) (γ : Γ) :
    a.val γ + b.val γ = (splitKind a b 0).val γ + (splitKind a b 1).val γ := by
  have h : CM.Weight c 2 (fun x => a.val x + b.val x) := by
    intro x
    have ha := a.prop.2 x
    have hb := b.prop.2 x
    dsimp only
    omega
  simpa only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,splitKind]
    using (CM.sum_layers h e γ).symm

private theorem first_positive (a b : Kind) (γ : Γ) (he : e γ = true) :
    0 < (splitKind a b 0).val γ ↔ 0 < a.val γ + b.val γ := by
  simp only [splitKind,CM.layer,he,if_true]
  split <;> omega

/-- A type is determined by its support on the oriented half. -/
theorem kind_ext {a b : Kind}
    (h : ∀ γ, e γ = true → (0 < a.val γ ↔ 0 < b.val γ)) : a = b := by
  apply Subtype.ext
  funext γ
  have ha := a.prop.2 γ
  have hb := b.prop.2 γ
  cases he : e γ with
  | true =>
    have := h γ he
    omega
  | false =>
    have := h (c γ) (by rw [orient,he]; rfl)
    omega

variable {M : Type*} [Monoid M] (μ : Kind → M)
    (pair : ∀ a b c d : Kind, (∀ γ, a.val γ + b.val γ = c.val γ + d.val γ) →
      μ a * μ b = μ c * μ d)

include pair in
private theorem peel (a : Kind) (xs : List Kind) :
    ∃ (u : Kind) (tail : List Kind),
      count (a :: xs) = count (u :: tail) ∧
      ((a :: xs).map μ).prod = μ u * (tail.map μ).prod ∧
      ∀ γ, e γ = true → (0 < u.val γ ↔ 0 < count (a :: xs) γ) := by
  induction xs generalizing a with
  | nil => exact ⟨a,[],rfl,by simp,fun _ _ => by simp⟩
  | cons b xs ih =>
    obtain ⟨v,ys,hc,hp,hv⟩ := ih b
    refine ⟨splitKind a v 0,splitKind a v 1 :: ys,?_,?_,?_⟩
    · funext γ
      rw [count_cons,hc,count_cons,count_cons,count_cons,← add_assoc,split_sum,add_assoc]
    · rw [List.map_cons,List.prod_cons,hp,List.map_cons,List.prod_cons,← mul_assoc,
        pair _ _ _ _ (split_sum a v),mul_assoc]
    · intro γ he
      rw [first_positive _ _ γ he,count_cons]
      have := hv γ he
      omega

include pair in
/-- Pair relations generate all relations, even with a noncommutative
target monoid. No cancellation in that monoid is needed. -/
theorem prod_eq (xs ys : List Kind) (h : count xs = count ys) :
    (xs.map μ).prod = (ys.map μ).prod := by
  suffices aux : ∀ n : ℕ, ∀ as bs : List Kind, as.length = n → count as = count bs →
      (as.map μ).prod = (bs.map μ).prod from aux _ xs ys rfl h
  intro n
  induction n with
  | zero =>
    intro as bs hl he
    have hbl := (length_eq he).symm.trans hl
    rw [List.length_eq_zero_iff.mp hl,List.length_eq_zero_iff.mp hbl]
  | succ n ih =>
    intro as bs hl he
    have hbl := (length_eq he).symm.trans hl
    cases as with
    | nil => simp at hl
    | cons a as =>
      cases bs with
      | nil => simp at hbl
      | cons b bs =>
        obtain ⟨u,us,hu,pu,eu⟩ := peel μ pair a as
        obtain ⟨v,vs,hv,pv,ev⟩ := peel μ pair b bs
        have uv : u = v := kind_ext fun γ hγ => by rw [eu γ hγ,ev γ hγ,he]
        subst v
        have hus : us.length = n := by simpa using (length_eq hu).symm.trans hl
        have eq : count us = count vs := by
          funext γ
          have ht := congrFun (hu.symm.trans (he.trans hv)) γ
          rw [count_cons,count_cons] at ht
          exact Nat.add_left_cancel ht
        rw [pu,pv,ih _ _ hus eq]

/-- The oriented support is the union of the two supports. -/
def upper (a b : Kind) : Kind := splitKind a b 0

/-- The oriented support is the intersection of the two supports. -/
def lower (a b : Kind) : Kind := splitKind a b 1

theorem upper_val (a b : Kind) :
    (upper a b).val = CM.layer Galois.c e (fun γ => a.val γ + b.val γ) 0 := rfl

theorem lower_val (a b : Kind) :
    (lower a b).val = CM.layer Galois.c e (fun γ => a.val γ + b.val γ) 1 := rfl

theorem upper_lower (a b : Kind) (γ : Γ) :
    a.val γ + b.val γ = (upper a b).val γ + (lower a b).val γ :=
  split_sum a b γ

variable (sortPair : ∀ a b : Kind, μ a * μ b = μ (upper a b) * μ (lower a b))

include sortPair in
theorem pair_of_sort (a b c d : Kind)
    (h : ∀ γ, a.val γ + b.val γ = c.val γ + d.val γ) :
    μ a * μ b = μ c * μ d := by
  have hu : upper a b = upper c d := by
    apply Subtype.ext
    rw [upper_val,upper_val,funext h]
  have hl : lower a b = lower c d := by
    apply Subtype.ext
    rw [lower_val,lower_val,funext h]
  rw [sortPair a b,sortPair c d,hu,hl]

include sortPair in
/-- One prescribed identity for each ordered pair suffices for lists
of any length. -/
theorem prod_eq_of_sort (xs ys : List Kind) (h : count xs = count ys) :
    (xs.map μ).prod = (ys.map μ).prod :=
  prod_eq μ (pair_of_sort μ sortPair) xs ys h

theorem pair_iff_sort :
    (∀ a b c d : Kind, (∀ γ, a.val γ + b.val γ = c.val γ + d.val γ) →
      μ a * μ b = μ c * μ d) ↔
    (∀ a b : Kind, μ a * μ b = μ (upper a b) * μ (lower a b)) :=
  ⟨fun h a b => h _ _ _ _ (upper_lower a b),pair_of_sort μ⟩

end PeriodFactor.Numbers.CMPairs
