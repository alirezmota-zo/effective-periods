import CMSaturation
import CMOpen

/-! # A criterion using units and prime ideals -/
noncomputable section
namespace PeriodFactor.Numbers.CMPairs
open Galois
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

def UnitGeneration (μ : Kind → P) : Prop :=
  ∀ z : ℂ, z ≠ 0 → z ∈ opened → z⁻¹ ∈ opened →
    ∃ (d : ℕ) (xs : List Kind) (u : kˣ),
      (tau:ℂ)^d * z = ((algebraMap k P ↑u * (xs.map μ).prod : P):ℂ)

theorem generation_iff (μ : Kind → P) :
    UnitGeneration μ ↔ ∀ a : P, TateDiv a → ∃ (d : ℕ) (xs : List Kind),
      rel (tau^d*a) (xs.map μ).prod := by
  constructor
  · intro H a ha
    have hn : (a:ℂ) ≠ 0 := by
      obtain ⟨m,b,hb⟩ := ha
      intro h
      have he : a = 0 := Subtype.ext h
      exact pow_ne_zero m tau_ne_zero (by rw [hb,he,zero_mul])
    have hu := (unit_iff _ hn).mpr ⟨0,a,ha,by simp⟩
    obtain ⟨d,xs,u,e⟩ := H _ hn hu.1 hu.2
    exact ⟨d,xs,u,Subtype.ext (by simpa only [Subalgebra.coe_mul,Subalgebra.coe_pow] using e)⟩
  · intro H z hz h hi
    obtain ⟨i,a,ha,he⟩ := (unit_iff _ hz).mp ⟨h,hi⟩
    obtain ⟨d,xs,u,e⟩ := H a ha
    refine ⟨d+i,xs,u,?_⟩
    rw [pow_add,mul_assoc,he,← e]
    simp only [Subalgebra.coe_mul,Subalgebra.coe_pow]

structure UnitTest (μ : Kind → P) : Prop where
  anchor : rel (μ seed * μ (opposite seed)) tau
  sort : ∀ a b, rel (μ a * μ b) (μ (upper a b) * μ (lower a b))
  faces : ∀ γ : Γ, ∃ p : Ideal P, p.IsPrime ∧ tau ∈ p ∧
    ∀ a : Kind, a.val γ = 0 → μ a ∉ p
  units : UnitGeneration μ

theorem tests_iff (μ : Kind → P) : UnitTest μ ↔ LocalTests μ :=
  ⟨fun H => ⟨H.anchor,H.sort,(faces_iff μ).mpr H.faces,(generation_iff μ).mp H.units⟩,
    fun H => ⟨H.anchor,H.sort,(faces_iff μ).mp H.face,(generation_iff μ).mpr H.localized⟩⟩

theorem unitTest_iff : (∃ μ : Kind → P, UnitTest μ) ↔ Nonempty TateWeights :=
  (exists_congr tests_iff).trans local_iff

theorem target_unit_test (h : Target) : ∃ μ : Kind → P, UnitTest μ :=
  unitTest_iff.mpr (target_weights h)

end PeriodFactor.Numbers.CMPairs
#print axioms PeriodFactor.Numbers.CMPairs.unitTest_iff
#print axioms PeriodFactor.Numbers.CMPairs.target_unit_test
