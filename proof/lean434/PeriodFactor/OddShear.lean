import PeriodFactor.ConcreteEight

/-! # Automorphisms fixing the Tate period act by triangular shears -/
noncomputable section
namespace PeriodFactor.Numbers
open Matrix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

theorem eight_shear (σ : ℂ ≃ₐ[k] ℂ) (hs : σ (tau:ℂ) = (tau:ℂ))
    (A : Matrix (Fin 3) (Fin 3) ℂ) (h : A * blockEight = blockEight.map σ) :
    ∃ c : ℂ, A = !![1,0,0;
      (σ (zetaThree:ℂ)-(zetaThree:ℂ))/(tau:ℂ)^3,1,0;
      c,(σ (zetaFive:ℂ)-(zetaFive:ℂ))/(tau:ℂ)^5,1] := by
  refine ⟨((σ (cornerEight:ℂ)-(cornerEight:ℂ))-
    (σ (zetaFive:ℂ)-(zetaFive:ℂ))*(zetaThree:ℂ))/(tau:ℂ)^8,?_⟩
  apply blockEight_unit.mul_left_inj.mp
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockEight,Matrix.mul_apply,Fin.sum_univ_succ,-coe_tau,hs] <;>
    field_simp [tau_cne] <;> ring

end PeriodFactor.Numbers
