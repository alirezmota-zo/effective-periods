import CMPairs
import CMScalar

/-! # Reconstructing all divisor labels from products of weight-one representatives -/
noncomputable section
namespace PeriodFactor.Numbers.CMPairs
open Galois
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

def opposite (a : Kind) : Kind :=
  ⟨fun γ => 1 - a.val γ,sub_ok (const_ok 1) a.property.1,fun γ => by
    have := a.property.2 γ
    dsimp
    omega⟩

theorem opposite_sum (a : Kind) (γ : Γ) : a.val γ + (opposite a).val γ = 1 := by
  have := a.property.2 γ
  change a.val γ + (1 - a.val γ) = 1
  omega

theorem opposite_list (xs : List Kind) (γ : Γ) :
    count xs γ + count (xs.map opposite) γ = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,count_cons,count_cons,List.length_cons]
    have := opposite_sum a γ
    omega

/-- The first three tests constrain the arithmetic of proposed representatives.
The last tests exhaustion of the divisors of Tate powers. -/
structure Certificate (μ : Kind → P) : Prop where
  complement : ∀ a, rel (μ a * μ (opposite a)) tau
  pair : ∀ a b c d : Kind, (∀ γ, a.val γ + b.val γ = c.val γ + d.val γ) →
    rel (μ a * μ b) (μ c * μ d)
  balance : ∀ xs : List Kind, ∀ m : ℕ, rel (xs.map μ).prod (tau^m) → ∀ γ, count xs γ = m
  exhaust : ∀ a : P, TateDiv a → ∃ xs : List Kind, rel a (xs.map μ).prod

namespace Certificate
variable {μ : Kind → P} (C : Certificate μ)

include C in
theorem paired (xs : List Kind) :
    rel ((xs.map μ).prod * ((xs.map opposite).map μ).prod) (tau^xs.length) := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,List.length_nil,pow_zero,one_mul]; exact rel.refl _
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    rw [mul_mul_mul_comm]
    exact (C.complement a).mul ih

include C in
theorem unique {xs ys : List Kind} (e : rel (xs.map μ).prod (ys.map μ).prod) :
    count xs = count ys := by
  have h := (e.mul (rel.refl ((ys.map opposite).map μ).prod)).trans (C.paired ys)
  rw [← List.prod_append,← List.map_append] at h
  funext γ
  have t := C.balance _ _ h γ
  rw [count_append] at t
  exact Nat.add_right_cancel (t.trans (opposite_list ys γ).symm)

open scoped Classical in
def label (a : P) : Γ → ℕ :=
  if h : TateDiv a then count (C.exhaust a h).choose else fun _ => 0

theorem compute {a : P} (h : TateDiv a) {xs : List Kind}
    (e : rel a (xs.map μ).prod) : C.label a = count xs := by
  rw [label,dif_pos h]
  exact C.unique ((C.exhaust a h).choose_spec.symm.trans e)

theorem tau_label : C.label tau = fun _ => 1 := by
  let a : Kind := ⟨first,first_ok,first_type⟩
  have hx : rel tau ([a,opposite a].map μ).prod := by
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
      (C.complement a).symm
  rw [C.compute ⟨1,by simp⟩ hx]
  funext γ
  simpa using opposite_sum a γ

theorem label_mul {a b : P} (ha : TateDiv a) (hb : TateDiv b) :
    C.label (a*b) = fun γ => C.label a γ + C.label b γ := by
  obtain ⟨xs,hx⟩ := C.exhaust a ha
  obtain ⟨ys,hy⟩ := C.exhaust b hb
  have e := hx.mul hy
  rw [← List.prod_append,← List.map_append] at e
  rw [C.compute (ha.mul hb) e,C.compute ha hx,C.compute hb hy]
  exact funext (count_append xs ys)

theorem type_witness (n : Γ → ℕ) (ho : ok n) (hw : CM.Weight c 1 n) :
    ∃ a : P, a ∣ tau ∧ C.label a = n := by
  let i : Kind := ⟨n,ho,hw⟩
  obtain ⟨u,h⟩ := (C.complement i).symm
  have hd : μ i ∣ tau := ⟨algebraMap k P ↑u * μ (opposite i), h.trans (mul_left_comm _ _ _)⟩
  refine ⟨μ i,hd,?_⟩
  have he : rel (μ i) ([i].map μ).prod := by
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact rel.refl _
  rw [C.compute ⟨1,by simpa using hd⟩ he]
  funext γ
  simp [i]


include C in
theorem products (xs ys : List Kind) :
    rel (xs.map μ).prod (ys.map μ).prod ↔ count xs = count ys := by
  refine ⟨fun e => C.unique e, fun h => q_eq.mp ?_⟩
  have e : ∀ a b c d : Kind, (∀ γ, a.val γ + b.val γ = c.val γ + d.val γ) →
      (q ∘ μ) a * (q ∘ μ) b = (q ∘ μ) c * (q ∘ μ) d := by
    intro a b c d f
    simp only [Function.comp_apply,← map_mul]
    exact q_eq.mpr (C.pair _ _ _ _ f)
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
  exact prod_eq (q ∘ μ) e xs ys h

def weights : TateWeights where
  w := C.label
  tate := C.tau_label
  mul := C.label_mul
  regular := by
    intro a ha
    obtain ⟨xs,hx⟩ := C.exhaust a ha
    rw [C.compute ha hx]
    exact ⟨count_ok xs,xs.length,count_weight xs⟩
  scalar := by
    intro a b ha hb e
    obtain ⟨xs,hx⟩ := C.exhaust a ha
    obtain ⟨ys,hy⟩ := C.exhaust b hb
    rw [C.compute ha hx,C.compute hb hy] at e
    exact hx.trans (((C.products _ _).mpr e).trans hy.symm)
  types := C.type_witness

end Certificate
end PeriodFactor.Numbers.CMPairs
#print axioms PeriodFactor.Numbers.CMPairs.Certificate.weights
