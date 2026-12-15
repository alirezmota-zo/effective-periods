import PeriodFactor.Galois
import PeriodFactor.Divisor

/-!
# Reconstructing the divisor system from weights on Tate divisors alone

Only weight-one labels need representatives as input.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Galois CM

def TateDiv (a : P) : Prop := ∃ m : ℕ, a ∣ tau^m

theorem TateDiv.mul {a b : P} (ha : TateDiv a) (hb : TateDiv b) : TateDiv (a*b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨i+j,by rw [pow_add]; exact mul_dvd_mul hi hj⟩

theorem unit_div {u : P} (h : IsUnit u) : TateDiv u := ⟨0,h.dvd⟩

structure TateWeights where
  w : P → Γ → ℕ
  tate : w tau = fun _ => 1
  mul : ∀ {a b}, TateDiv a → TateDiv b → w (a*b) = fun γ => w a γ + w b γ
  regular : ∀ {a}, TateDiv a → ok (w a) ∧ ∃ s, Weight c s (w a)
  scalar : ∀ {a b}, TateDiv a → TateDiv b → w a = w b → ∃ u : kˣ, a = algebraMap k P ↑u * b
  types : ∀ n, ok n → Weight c 1 n → ∃ a : P, a ∣ tau ∧ w a = n

namespace TateWeights
variable (F : TateWeights) {a b : P} {n f : Γ → ℕ} {w : ℕ}

theorem one : F.w 1 = fun _ => 0 := by
  have e := F.mul (unit_div isUnit_one) (unit_div isUnit_one)
  rw [one_mul] at e
  funext x
  have := congrFun e x
  omega

theorem unit_zero (h : IsUnit a) : F.w a = fun _ => 0 := by
  obtain ⟨u,rfl⟩ := h
  have e := F.mul (unit_div u.isUnit) (unit_div (u⁻¹).isUnit)
  rw [Units.mul_inv,F.one] at e
  funext x
  have := congrFun e x
  omega

include F in
theorem units (a : P) : IsUnit a ↔ ∃ u : kˣ, a = algebraMap k P ↑u := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := F.scalar (unit_div h) (unit_div isUnit_one) ((F.unit_zero h).trans F.one.symm)
    exact ⟨u,by rwa [mul_one] at e⟩
  · rintro ⟨u,rfl⟩
    exact u.isUnit.map _

def Ray (n : Γ → ℕ) (a : P) : Prop := TateDiv a ∧ F.w a = n

theorem ray_mul (ha : F.Ray n a) (hb : F.Ray f b) :
    F.Ray (fun x => n x + f x) (a*b) :=
  ⟨ha.1.mul hb.1, by rw [F.mul ha.1 hb.1,ha.2,hb.2]⟩

theorem associated (ha : F.Ray n a) (hb : F.Ray n b) : Associated a b := by
  obtain ⟨u,hu⟩ := F.scalar ha.1 hb.1 (ha.2.trans hb.2.symm)
  rw [hu]
  exact associated_unit_mul_left _ _ (u.isUnit.map _)

theorem one_ray : F.Ray (fun _ => 0) 1 := ⟨unit_div isUnit_one,F.one⟩

/-- Produce every balanced weight from the type witnesses alone. -/
theorem realize (ho : ok n) (hw : Weight c w n) : ∃ a, F.Ray n a := by
  induction w generalizing n with
  | zero =>
    have h : n = fun _ => 0 := by
      funext x
      have := hw x
      change n x = 0
      omega
    exact ⟨1,h.symm ▸ F.one_ray⟩
  | succ w ih =>
    let l := layer c e n 0
    have hl : Weight c 1 l := layer_is_type invol orient n 0
    have le (x : Γ) : l x ≤ n x := by
      have := hw x
      dsimp only [l,layer]
      split <;> split <;> omega
    have hr : Weight c w (fun x => n x - l x) := by
      intro x
      have := hl x
      have := hw x
      have h := le x
      have h' := le (c x)
      dsimp only
      omega
    have hc : ok l := layer_ok ho 0
    obtain ⟨u,hu,hu₀⟩ := F.types l hc hl
    obtain ⟨v,hv⟩ := ih (sub_ok ho hc) hr
    have he : (fun x => l x + (n x - l x)) = n :=
      funext fun x => Nat.add_sub_of_le (le x)
    exact ⟨u*v,he ▸ F.ray_mul (show F.Ray l u from ⟨⟨1,by simpa using hu⟩,hu₀⟩) hv⟩

def valid (n : Γ → ℕ) : Prop := ok n ∧ ∃ w, Weight c w n

open scoped Classical in
def μ (n : Γ → ℕ) : P :=
  if h : valid n then
    if n = fun _ => 0 then 1 else (F.realize h.1 h.2.choose_spec).choose
  else 0

theorem zero_label : F.μ (fun _ => 0) = 1 := by
  have hz : valid (fun _ => 0) := ⟨const_ok 0,0,fun _ => rfl⟩
  simp [μ,hz]

theorem ray_μ (ho : ok n) (hw : Weight c w n) : F.Ray n (F.μ n) := by
  have hv : valid n := ⟨ho,w,hw⟩
  by_cases he : n = fun _ => 0
  · rw [he,F.zero_label]
    exact F.one_ray
  · rw [μ, dif_pos hv,if_neg he]
    exact (F.realize hv.1 hv.2.choose_spec).choose_spec

theorem tate_rep : Associated tau (F.μ (fun _ => 1)) :=
  F.associated ⟨⟨1,by simp⟩,F.tate⟩
    (F.ray_μ (const_ok 1) (w := 2) (fun _ => rfl))

theorem multiply {i j : ℕ} (hn : ok n) (hw : Weight c i n)
    (hf : ok f) (hv : Weight c j f) :
    Associated (F.μ n * F.μ f) (F.μ (fun x => n x + f x)) := by
  have h : Weight c (i+j) (fun x => n x + f x) := by
    intro x
    have := hw x
    have := hv x
    dsimp only
    omega
  exact F.associated (F.ray_mul (F.ray_μ hn hw) (F.ray_μ hf hv))
    (F.ray_μ (add_ok hn hf) h)

def system : CM.System tau Γ where
  c := c
  invol := invol
  e := e
  orient := orient
  ok := ok
  const_ok := const_ok
  add_ok := add_ok
  sub_ok := sub_ok
  layer_ok := layer_ok
  μ := F.μ
  zero := Associated.of_eq F.zero_label
  tate := F.tate_rep
  mul := F.multiply
  inj := by
    intro i j n f hn hw hf hv h
    obtain ⟨u,hu⟩ := h
    have r := F.ray_μ hn hw
    have s := F.ray_μ hf hv
    have eq := F.mul r.1 (unit_div u.isUnit)
    rw [hu,r.2,s.2,F.unit_zero u.isUnit] at eq
    exact eq.symm
  cover := by
    intro a m ha
    have h : TateDiv a := ⟨m,ha⟩
    obtain ⟨ho,i,hw⟩ := F.regular h
    exact ⟨i,F.w a,ho,hw,F.associated ⟨h,rfl⟩ (F.ray_μ ho hw)⟩

end TateWeights
end PeriodFactor.Numbers

