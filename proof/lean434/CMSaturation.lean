import CMRemove
import CMConverse
import CMFaces

/-! # One level of divisibility suffices

The localized expression for a divisor allows a Tate denominator.
Only a single copy of the Tate period is checked in the divisibility
test. Sorting and descent handle all higher powers.
-/
noncomputable section
namespace PeriodFactor.Numbers.CMPairs
open Galois
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000

def seed : Kind := ⟨first, first_ok, first_type⟩

structure LocalTests (μ : Kind → P) : Prop where
  anchor : rel (μ seed * μ (opposite seed)) tau
  sort : ∀ a b, rel (μ a * μ b) (μ (upper a b) * μ (lower a b))
  face : FaceTest μ
  localized : ∀ a : P, TateDiv a → ∃ (d : ℕ) (xs : List Kind),
    rel (tau ^ d * a) (xs.map μ).prod

variable {μ : Kind → P}
namespace LocalTests
variable (L : LocalTests μ)
include L

theorem order (a b : Kind) :
    (q ∘ μ) a * (q ∘ μ) b = (q ∘ μ) (upper a b) * (q ∘ μ) (lower a b) := by
  simp only [Function.comp_apply,← map_mul]
  exact q_eq.mpr (L.sort a b)

theorem pair (a b c d : Kind) (h : ∀ γ, a.val γ + b.val γ = c.val γ + d.val γ) :
    rel (μ a * μ b) (μ c * μ d) := by
  apply q_eq.mp
  rw [map_mul,map_mul]
  exact pair_of_sort (q ∘ μ) L.order a b c d h

theorem complement (a : Kind) : rel (μ a * μ (opposite a)) tau :=
  (L.pair _ _ _ _ fun γ => (opposite_sum a γ).trans (opposite_sum seed γ).symm).trans L.anchor

theorem sorted (xs ys : List Kind) (e : count xs = count ys) :
    rel (xs.map μ).prod (ys.map μ).prod := by
  apply q_eq.mp
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
  exact prod_eq_of_sort (q ∘ μ) L.order xs ys e

theorem strip (xs : List Kind) (hd : tau ∣ (xs.map μ).prod) :
    ∃ ys : List Kind, rel (xs.map μ).prod (tau * (ys.map μ).prod) ∧
      ∀ γ, count xs γ = 1 + count ys γ := by
  obtain ⟨ys,e⟩ := remove_one xs (L.face xs hd)
  have h : count xs = count (seed :: opposite seed :: ys) := by
    funext γ
    rw [e γ,count_cons,count_cons,← add_assoc,opposite_sum]
  have f := L.sorted _ _ h
  rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← mul_assoc] at f
  exact ⟨ys,f.trans (L.anchor.mul (rel.refl _)),e⟩

theorem nonunit (a : Kind) : ¬ IsUnit (μ a) := by
  intro hu
  obtain ⟨v,hv⟩ := L.complement a
  have hd : tau ∣ ([opposite a].map μ).prod := by
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    apply (IsUnit.dvd_mul_left hu).mp
    rw [hv]
    exact dvd_mul_left _ _
  obtain ⟨γ,hγ⟩ : ∃ γ, a.val γ = 1 := by
    by_cases h : a.val inclusion = 1
    · exact ⟨_,h⟩
    · exact ⟨Galois.c inclusion,by have := a.property.2 inclusion; omega⟩
  have h := L.face _ hd γ
  simp [opposite,hγ] at h

theorem balance (xs : List Kind) (m : ℕ) (e : rel (xs.map μ).prod (tau ^ m)) :
    ∀ γ, count xs γ = m := by
  induction m generalizing xs with
  | zero =>
    cases xs with
    | nil => exact fun _ => rfl
    | cons a xs =>
      obtain ⟨u,h⟩ := e
      rw [pow_zero,mul_one,List.map_cons,List.prod_cons] at h
      have hu := u.isUnit.map (algebraMap k P)
      rw [← h] at hu
      exact (L.nonunit a (isUnit_of_mul_isUnit_left hu)).elim
  | succ m ih =>
    rw [pow_succ'] at e
    obtain ⟨u,h⟩ := e
    have hd : tau ∣ (xs.map μ).prod := by rw [h,mul_left_comm]; exact dvd_mul_right _ _
    obtain ⟨ys,hy,hc⟩ := L.strip xs hd
    obtain ⟨v,hv⟩ := hy.symm.trans ⟨u,h⟩
    rw [mul_left_comm (algebraMap k P ↑v)] at hv
    have he := ih ys ⟨v,mul_left_cancel₀ tau_ne_zero hv⟩
    intro γ
    rw [hc γ,he γ,add_comm]

theorem exhaust (a : P) (ha : TateDiv a) : ∃ xs : List Kind, rel a (xs.map μ).prod := by
  obtain ⟨d,xs,h⟩ := L.localized a ha
  clear ha
  induction d generalizing xs with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact ⟨xs,h⟩
  | succ d ih =>
    rw [pow_succ',mul_assoc] at h
    obtain ⟨u,e⟩ := h.symm
    have hd : tau ∣ (xs.map μ).prod := by rw [e,mul_left_comm]; exact dvd_mul_right _ _
    obtain ⟨ys,hy,_⟩ := L.strip xs hd
    obtain ⟨v,hv⟩ := h.trans hy
    rw [mul_left_comm (algebraMap k P ↑v)] at hv
    exact ih ys ⟨v,mul_left_cancel₀ tau_ne_zero hv⟩

theorem certificate : Certificate μ := ⟨L.complement,L.pair,L.balance,L.exhaust⟩

end LocalTests

theorem Certificate.localTests (C : Certificate μ) : LocalTests μ := by
  refine ⟨C.complement _,fun a b => C.pair _ _ _ _ (upper_lower a b),?_,?_⟩
  · rintro xs ⟨b,hb⟩ γ
    obtain ⟨u,hu⟩ := (C.paired xs).symm
    have ht : TateDiv b := by
      refine ⟨xs.length,?_⟩
      rw [hu,hb]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    obtain ⟨ys,hy⟩ := C.exhaust b ht
    have ee : rel (xs.map μ).prod ((seed :: opposite seed :: ys).map μ).prod := by
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← mul_assoc,hb]
      exact (C.complement seed).symm.mul hy
    have he := congrFun (C.unique ee) γ
    rw [count_cons,count_cons,← add_assoc,opposite_sum] at he
    omega
  · intro a ha
    obtain ⟨xs,h⟩ := C.exhaust a ha
    exact ⟨0,xs,by simpa using h⟩

theorem local_iff : (∃ μ : Kind → P, LocalTests μ) ↔ Nonempty TateWeights :=
  ⟨fun ⟨_,L⟩ => ⟨L.certificate.weights⟩,fun ⟨W⟩ =>
    let h := from_weights W
    ⟨h.choose,h.choose_spec.localTests⟩⟩

end PeriodFactor.Numbers.CMPairs
#print axioms PeriodFactor.Numbers.CMPairs.local_iff
