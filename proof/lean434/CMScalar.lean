import PeriodFactor.TateWeights
import Mathlib.GroupTheory.Congruence.Hom

/-! # Effective periods modulo nonzero algebraic scalars -/

noncomputable section
namespace PeriodFactor.Numbers.CMPairs

def rel (a b : P) : Prop := ∃ u : kˣ, a = algebraMap k P ↑u * b

namespace rel
variable {a b c d : P}

theorem refl (a : P) : rel a a := ⟨1, by simp⟩

theorem symm (h : rel a b) : rel b a := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]⟩

theorem trans (h : rel a b) (h' : rel b c) : rel a c := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨u * v, by rw [Units.val_mul, map_mul, mul_assoc]⟩

theorem mul (h : rel a b) (h' : rel c d) : rel (a*c) (b*d) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨u * v, by rw [Units.val_mul, map_mul, mul_mul_mul_comm]⟩

end rel

def scalarCon : Con P where
  r := rel
  iseqv := ⟨rel.refl, rel.symm, rel.trans⟩
  mul' := rel.mul

abbrev ScalarQuot := scalarCon.Quotient

def q : P →* ScalarQuot := scalarCon.mk'

theorem q_eq {a b : P} : q a = q b ↔ rel a b := scalarCon.eq

end PeriodFactor.Numbers.CMPairs
