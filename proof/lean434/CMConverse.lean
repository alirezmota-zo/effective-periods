import CMReduction
import CMProducts
import RecoverWeights

/-! # Necessity of the four numerical tests -/
noncomputable section
namespace PeriodFactor.Numbers.CMPairs
open Galois
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem tate_power (W : TateWeights) (n : ℕ) : W.w (tau^n) = fun _ => n := by
  induction n with
  | zero => rw [pow_zero,W.one]
  | succ n ih =>
    rw [pow_succ,W.mul ⟨n,dvd_refl _⟩ ⟨1,by simp⟩,ih,W.tate]

theorem from_weights (W : TateWeights) : ∃ μ : Kind → P, Certificate μ := by
  obtain ⟨μ,h,g⟩ := of_weights W
  have td (x : Kind) : TateDiv (μ x) := ⟨1,by simpa only [pow_one] using (h x).1⟩
  refine ⟨μ,?_,?_,?_,g⟩
  · intro a
    apply W.scalar ((td a).mul (td (opposite a))) ⟨1,by simp⟩
    rw [W.mul (td a) (td _),(h a).2,(h _).2,W.tate]
    exact funext (opposite_sum a)
  · intro a b c d f
    apply W.scalar ((td a).mul (td b)) ((td c).mul (td d))
    rw [W.mul (td a) (td b),W.mul (td c) (td d),(h a).2,(h b).2,(h c).2,(h d).2]
    exact funext f
  · rintro xs m ⟨u,e⟩ γ
    have hU := u.isUnit.map (algebraMap k P)
    have hx := (weight_prod W μ h xs).2
    rw [e,W.mul (unit_div hU) ⟨m,dvd_refl _⟩,W.unit_zero hU,tate_power] at hx
    simpa using congrFun hx.symm γ

theorem iff_weights : (∃ μ : Kind → P, Certificate μ) ↔ Nonempty TateWeights :=
  ⟨fun ⟨_,C⟩ => ⟨C.weights⟩,fun ⟨W⟩ => from_weights W⟩

theorem necessary (h : Target) : ∃ μ : Kind → P, Certificate μ :=
  iff_weights.mpr (target_weights h)

end PeriodFactor.Numbers.CMPairs
#print axioms PeriodFactor.Numbers.CMPairs.iff_weights
#print axioms PeriodFactor.Numbers.CMPairs.necessary
