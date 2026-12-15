import CMPairs
import PeriodFactor.TateWeights

/-! # Recovering products of CM types from weights on Tate divisors

The list of indicators is constructed using the fixed Galois orientation.
Its length equals the common conjugate sum of the divisor's label.
-/
noncomputable section
namespace PeriodFactor.Numbers.CMPairs
open Galois

theorem weight_prod (W : TateWeights) (μ : Kind → P)
    (h : ∀ x, μ x ∣ tau ∧ W.w (μ x) = x.val) (xs : List Kind) :
    TateDiv (xs.map μ).prod ∧ W.w (xs.map μ).prod = count xs := by
  induction xs with
  | nil =>
    rw [List.map_nil,List.prod_nil]
    exact ⟨unit_div isUnit_one,W.one⟩
  | cons x xs ih =>
    have hx : TateDiv (μ x) := ⟨1,by simpa only [pow_one] using (h x).1⟩
    rw [List.map_cons,List.prod_cons]
    refine ⟨hx.mul ih.1,?_⟩
    rw [W.mul hx ih.1,(h x).2,ih.2]
    exact (funext (count_cons x xs)).symm

theorem layered {n : Γ → ℕ} {m : ℕ} (ho : Galois.ok n)
    (hw : CM.Weight Galois.c m n) :
    ∃ xs : List Kind, xs.length = m ∧ count xs = n := by
  let L : ℕ → Kind := fun j =>
    ⟨CM.layer Galois.c e n j, layer_ok ho j, CM.layer_is_type invol orient n j⟩
  refine ⟨(List.range m).map L,by simp,?_⟩
  funext γ
  refine Eq.trans ?_ (CM.sum_layers hw e γ)
  suffices h : ∀ d : ℕ, count ((List.range d).map L) γ =
      ∑ j ∈ Finset.range d, CM.layer Galois.c e n j γ from h m
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,List.map_append,Finset.sum_range_succ,← ih,count_append]
    simp [L]

theorem of_weights (W : TateWeights) :
    ∃ μ : Kind → P, (∀ x, μ x ∣ tau ∧ W.w (μ x) = x.val) ∧
      (∀ a : P, TateDiv a → ∃ xs : List Kind, ∃ u : kˣ,
        a = algebraMap k P ↑u * (xs.map μ).prod) := by
  choose μ h using fun x : Kind => W.types x.val x.prop.1 x.prop.2
  refine ⟨μ,h,?_⟩
  intro a ha
  obtain ⟨ho,m,hw⟩ := W.regular ha
  obtain ⟨xs,_,hc⟩ := layered ho hw
  obtain ⟨hd,he⟩ := weight_prod W μ h xs
  exact ⟨xs,W.scalar ha hd (he.trans hc).symm⟩

end PeriodFactor.Numbers.CMPairs
#check PeriodFactor.Numbers.CMPairs.weight_prod
#check PeriodFactor.Numbers.CMPairs.of_weights
#print axioms PeriodFactor.Numbers.CMPairs.of_weights
