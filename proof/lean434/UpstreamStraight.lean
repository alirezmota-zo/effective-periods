import OAI.NumberTheory.Transcendence.Curves.Integrals.Straight
import Mathlib.RingTheory.Algebraic.Integral

/-! Direct adapter for the upstream project.
The reversed coefficient order is intentional. The last list letter
is integrated first. Directions are units, including at ordinary endpoints. -/

noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence Curves Curves.Series Curves.Tangent
open Set Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- These are the four fields of PeriodFactor.Numbers.SegmentODE,
expressed without importing the local development. -/
structure UnitLaws (q : ι ↪ ℂ) (F : ℝ → Words ℂ ι) (S : Words ℂ ι) : Prop where
  nil : ∀ t ∈ Ioo (0:ℝ) 1, F t [] = 1
  deriv : ∀ i l, (∃ j, (i :: l).getLast? = some j ∧ q j ≠ 0) →
    ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun s => F s (i :: l)) (F t l / ((t:ℂ) - q i)) t
  zero : ∀ i l, (∃ j, (i :: l).getLast? = some j ∧ q j ≠ 0) →
    Tendsto (fun t => F t (i :: l)) (𝓝[>] 0) (𝓝 0)
  one : ∀ i l, (∃ j, (i :: l).getLast? = some j ∧ q j ≠ 0) → q i ≠ 1 →
    Tendsto (fun t => F t (i :: l)) (𝓝[<] 1) (𝓝 (S (i :: l)))

theorem straight_laws {p : ι ↪ ℂ} (hp : Clear p) :
    UnitLaws p (forward p) (straight p) where
  nil _ ht := (traverse_forward hp ht).aug
  deriv i l _ _ ht := forward_deriv_cons hp ht i l
  zero i l h := by
    obtain ⟨j,hj,hne⟩ := h
    exact forward_tendsto_zero p (i :: l) j (List.mem_of_getLast? hj) hne
  one i l _ hi := forward_tendsto_one hp i l hi

theorem straight_unit (p : ι ↪ ℂ)
    (ho : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, (t:ℂ) ≠ p i) :
    UnitLaws p (forward p) (straight p) ∧ IsShuffle (straight p) ∧
    (∀ i, p i = 0 ∨ p i = 1 → straight p [i] = 0) ∧
    IsTraverse p (0,1) (1,-1) (straight p) := by
  have hp : Clear p := fun t ht => (mem_poleDomain p _).mpr (fun i => ho i t ht)
  exact ⟨straight_laws hp, shuffle_straight hp, straight_letter hp, traverse_straight hp⟩

/-- Normalize the punctures of the segment with endpoints a,b.
This existential form supplies the embedding together with its value on each letter. -/
theorem straight_between (p : ι ↪ ℂ) {a b : ℂ} (hab : a ≠ b)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hp : ∀ i, IsAlgebraic ℚ (p i))
    (ho : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, a + (t:ℂ) * (b - a) ≠ p i) :
    ∃ q : ι ↪ ℂ, (∀ i, q i = (p i - a) / (b - a)) ∧
    (∀ i, IsAlgebraic ℚ (q i)) ∧ (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, (t:ℂ) ≠ q i) ∧
    UnitLaws q (forward q) (straight q) ∧ IsShuffle (straight q) ∧
    (∀ i, q i = 0 ∨ q i = 1 → straight q [i] = 0) ∧
    IsTraverse p (a, Units.mk0 (b-a) (sub_ne_zero.mpr hab.symm))
      (b, Units.mk0 (a-b) (sub_ne_zero.mpr hab)) (straight q) := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let q : ι ↪ ℂ := ⟨fun i => (p i - a) / (b - a), by
    intro i j hij
    apply p.injective
    apply sub_left_injective (b := a)
    exact (div_left_inj' hd).mp hij⟩
  have hq (i) : IsAlgebraic ℚ (q i) := by
    change IsAlgebraic ℚ ((p i - a) / (b - a))
    rw [div_eq_mul_inv]
    exact ((hp i).sub ha).mul (hb.sub ha).inv
  have clear (i) (t : ℝ) (ht : t ∈ Ioo 0 1) : (t:ℂ) ≠ q i := by
    intro h
    apply ho i t ht
    rw [(eq_div_iff hd).mp h,add_sub_cancel]
  obtain ⟨ode,sh,van,tr⟩ := straight_unit q clear
  refine ⟨q,fun _ => rfl,hq,clear,ode,sh,van,?_⟩
  let c : ℂˣ := Units.mk0 (b-a) hd
  have he (i : ι) : p i = (c:ℂ) * q (id i) + a := by
    change p i = (b-a) * ((p i - a) / (b-a)) + a
    rw [mul_div_cancel₀ _ hd,sub_add_cancel]
  have ht := tr.affine (q := p) id c a he
  have h₀ : poleAffine c a (0,1) = (a,c) := by simp [poleAffine]
  have h₁ : poleAffine c a (1,-1) = (b,Units.mk0 (a-b) (sub_ne_zero.mpr hab)) := by
    apply Prod.ext
    · change (b-a)*1+a = b
      rw [mul_one,sub_add_cancel]
    · apply Units.ext
      change (b-a) * (-1) = a-b
      rw [mul_neg_one, neg_sub]
  rw [h₀,h₁,relabel_id] at ht
  exact ht

end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.straight_unit
#print axioms NumericalBridge.Segment.straight_between
