import PeriodFactor.AffineComm

/-!
# Detecting a translation from pairs of points

The relation can record the existence of a lift to an auxiliary system.
For the pair criterion it need only be closed under composition. Reversing
a pair supplies the inverse in the smaller relation of reversible motions.
-/

namespace PeriodFactor.FiniteMotion
variable {k : Type*} [Field k]

theorem translate {Z : k → k → Prop}
    (hm : ∀ a b u v, Z a b → Z u v → Z (a*u) (b*u+v)) (ho : Z 1 0)
    (hi : ∀ a b, Z a b → a ≠ 0 ∧ Z a⁻¹ (-b*a⁻¹))
    (hr : ∀ a b c : k, (∀ u v, Z u v → a*u + b*v + c = 0) → a=0 ∧ b=0 ∧ c=0) :
    ∃ d, d ≠ 0 ∧ Z 1 d := by
  by_contra! h
  have only (d : k) : Z 1 d ↔ d = 0 := by
    constructor
    · intro hd
      by_contra hne
      exact h d hne hd
    · rintro rfl
      exact ho
  have comm (a b u v : k) (hab : Z a b) (huv : Z u v) : b*u+v = v*a+b := by
    obtain ⟨hne,hinv⟩ := hi _ _ (hm _ _ _ _ huv hab)
    have he := hm _ _ _ _ (hm _ _ _ _ hab huv) hinv
    rw [mul_comm a u,mul_inv_cancel₀ hne,← add_mul,← sub_eq_add_neg] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((only _).mp he)).resolve_right (inv_ne_zero hne))
  have hz (a b : k) (hab : Z a b) : b = 0 := by
    refine (hr b (1-a) (-b) ?_).1
    intro u v huv
    calc
      _ = (b*u+v) - (v*a+b) := by ring
      _ = 0 := sub_eq_zero.mpr (comm a b u v hab huv)
  exact one_ne_zero (hr 0 1 0 (fun a b hab => by simp [hz a b hab])).2.1

theorem translate_pairs {ι : Type*} {T Y : ι → k} {G : ι → Prop}
    (ht : ∀ q, G q → T q ≠ 0)
    (hr : ∀ a b c : k, (∀ q r, G q → G r →
      a * (T r/T q) + b * (Y r - Y q * (T r/T q)) + c = 0) → a=0 ∧ b=0 ∧ c=0)
    {Z : k → k → Prop}
    (hm : ∀ a b u v, Z a b → Z u v → Z (a*u) (b*u+v)) (ho : Z 1 0)
    (hz : ∀ q r, G q → G r → Z (T r/T q) (Y r - Y q * (T r/T q))) :
    ∃ d, d ≠ 0 ∧ Z 1 d := by
  let R := fun a b : k => a ≠ 0 ∧ Z a b ∧ Z a⁻¹ (-b*a⁻¹)
  have mul (a b u v : k) (ha : R a b) (hu : R u v) : R (a*u) (b*u+v) := by
    refine ⟨mul_ne_zero ha.1 hu.1, hm _ _ _ _ ha.2.1 hu.2.1, ?_⟩
    have he : -(b*u+v) * (a*u)⁻¹ = -v*u⁻¹*a⁻¹ + -b*a⁻¹ := by
      rw [mul_inv_rev]
      calc
        _ = -v*u⁻¹*a⁻¹ + -b*(u*u⁻¹)*a⁻¹ := by ring
        _ = _ := by rw [mul_inv_cancel₀ hu.1,mul_one]
    rw [he,mul_inv_rev]
    exact hm _ _ _ _ hu.2.2 ha.2.2
  have inv (a b : k) (ha : R a b) : a ≠ 0 ∧ R a⁻¹ (-b*a⁻¹) := by
    refine ⟨ha.1,inv_ne_zero ha.1,ha.2.2,?_⟩
    rw [inv_inv,neg_mul b a⁻¹,neg_neg,mul_assoc,inv_mul_cancel₀ ha.1,mul_one]
    exact ha.2.1
  have pair (q r : ι) (hq : G q) (hr : G r) :
      R (T r/T q) (Y r - Y q * (T r/T q)) := by
    refine ⟨div_ne_zero (ht r hr) (ht q hq),hz q r hq hr,?_⟩
    rw [neg_sub,sub_mul,mul_assoc,mul_inv_cancel₀ (div_ne_zero (ht r hr) (ht q hq)),
        mul_one,inv_div]
    exact hz r q hr hq
  obtain ⟨d,hd,hR⟩ := translate (Z := R) mul (by simp [R,ho]) inv
    (fun a b c h => hr a b c (fun q r hq hr => h _ _ (pair q r hq hr)))
  exact ⟨d,hd,hR.2.1⟩

end PeriodFactor.FiniteMotion
