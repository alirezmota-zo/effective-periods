import OAI.NumberTheory.Transcendence.Exponential.CM.Type
import PeriodFactor.Countable
import Mathlib.FieldTheory.PrimitiveElement

/-! # A countable simultaneous choice of witnesses for every CM type -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers NumberField IntermediateField
open OAI.NumberTheory.Transcendence.Exponential

theorem count_number_fields :
    Set.Countable {K : IntermediateField ℚ k | NumberField K} := by
  letI : Countable k := countable_k
  refine (Set.countable_range (fun x : k => IntermediateField.adjoin ℚ {x})).mono ?_
  intro K hK
  letI : NumberField K := hK
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  refine ⟨x.val,le_antisymm (adjoin_simple_le_iff.mpr x.property) ?_⟩
  let L := IntermediateField.adjoin ℚ {x.val}
  have h : IntermediateField.adjoin ℚ {x} ≤ L.comap K.val :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self ℚ x.val)
  rw [hx] at h
  intro z hz
  exact h (show (⟨z,hz⟩ : K) ∈ (⊤ : IntermediateField ℚ K) from mem_top)

theorem count_cm {α : Type*}
    (R : ∀ (K : IntermediateField ℚ k), ∀ [NumberField K] [IsCMField K],
      CMType K → α → Prop)
    (h : ∀ (K : IntermediateField ℚ k), ∀ [NumberField K] [IsCMField K]
      (p : CMType K), ∃ x, R K p x) :
    ∃ S : Set α, S.Countable ∧ ∀ (K : IntermediateField ℚ k),
      ∀ [NumberField K] [IsCMField K] (p : CMType K), ∃ x ∈ S, R K p x := by
  classical
  let U := {K : IntermediateField ℚ k | NumberField K ∧ IsCMField K}
  have hc : U.Countable := count_number_fields.mono fun _ hK => hK.1
  let f (K : IntermediateField ℚ k) (hK : K ∈ U) (p : CMType K) :=
    (@h K hK.1 hK.2 p).choose
  refine ⟨⋃ K, ⋃ hK : K ∈ U, Set.range (f K hK),hc.biUnion fun K hK => ?_,?_⟩
  · letI : NumberField K := hK.1
    exact Set.countable_range _
  · intro K n c p
    have hK : K ∈ U := ⟨n,c⟩
    exact ⟨f K hK p,Set.mem_iUnion.mpr ⟨K,Set.mem_iUnion.mpr ⟨hK,p,rfl⟩⟩,
      (h K p).choose_spec⟩

end NumericalBridge
#print axioms NumericalBridge.count_number_fields
#print axioms NumericalBridge.count_cm

