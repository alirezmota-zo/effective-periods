import PeriodFactor.ConcreteEight
import PeriodFactor.RightMatrix
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# A polynomial parameterization of the triangular comparison matrix

The two nonzero pivots satisfy one binomial relation. Coprimality of
their exponents gives an explicit inverse on this open set.
-/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion MvPolynomial
set_option maxHeartbeats 1000000

def numTriangle (v : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![v 0 ^ 8,0,0; v 0 ^ 5 * v 1, v 0 ^ 5,0; -(v 3)/5,v 2,1]

theorem numTriangle_base :
    numTriangle ![(tau:ℂ),(zetaThree:ℂ),(zetaFive:ℂ),(zeta35:ℂ)] = blockEight := by
  simp [numTriangle,blockEight,cornerEight_val]

theorem numTriangle_exists {B : Matrix (Fin 3) (Fin 3) ℂ}
    (h : B 0 1 = 0 ∧ B 0 2 = 0 ∧ B 1 2 = 0 ∧ B 2 2 = 1 ∧ (B 0 0)^5 = (B 1 1)^8)
    (h0 : B 0 0 ≠ 0) (h1 : B 1 1 ≠ 0) : ∃ v, numTriangle v = B := by
  obtain ⟨h01,h02,h12,h22,h58⟩ := h
  let t := B 1 1 ^ 5 / B 0 0 ^ 3
  have e5 : t^5 = B 1 1 := by
    dsimp [t]
    rw [div_pow,div_eq_iff (pow_ne_zero 5 (pow_ne_zero 3 h0))]
    calc
      _ = B 1 1 * ((B 1 1)^8)^3 := by ring
      _ = _ := by rw [← h58]; ring
  have e8 : t^8 = B 0 0 := by
    dsimp [t]
    rw [div_pow,div_eq_iff (pow_ne_zero 8 (pow_ne_zero 3 h0))]
    calc
      _ = ((B 1 1)^8)^5 := by ring
      _ = _ := by rw [← h58]; ring
  refine ⟨![t,B 1 0 / B 1 1,B 2 1,-5*B 2 0],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numTriangle,e5,e8,h01,h02,h12,h22,mul_div_cancel₀ _ h1]

private def triangleVars : Fin 3 × Fin 3 → MvPolynomial (Fin 4) k :=
  flat !![X 0 ^ 8,0,0; X 0 ^ 5 * X 1, X 0 ^ 5,0; C (-(5:k)⁻¹) * X 3,X 2,1]

private theorem triangleVars_eval (v : Fin 4 → ℂ) (u : Fin 3 × Fin 3) :
    aeval v (triangleVars u) = flat (numTriangle v) u := by
  obtain ⟨i,j⟩ := u
  have h5 : ((5 : k) : ℂ) = 5 := map_ofNat (algebraMap k ℂ) 5
  fin_cases i <;> fin_cases j <;>
    simp [triangleVars,flat,numTriangle,map_inv₀,h5]
  ring

private theorem triangle_eval (v : Fin 4 → ℂ) (p : MvPolynomial (Fin 3 × Fin 3) k) :
    aeval v (aeval triangleVars p) = aeval (flat (numTriangle v)) p := by
  rw [comp_aeval_apply,show (fun u => aeval v (triangleVars u)) =
    flat (numTriangle v) from funext (triangleVars_eval v)]

theorem numTriangle_relations
    (H : AlgebraicIndependent k ![(tau:ℂ),(zetaThree:ℂ),(zetaFive:ℂ),(zeta35:ℂ)])
    (v : Fin 4 → ℂ) (p : MvPolynomial (Fin 3 × Fin 3) k) (hp : aeval (flat blockEight) p = 0) :
    aeval (flat (numTriangle v)) p = 0 := by
  have h : aeval triangleVars p = 0 := by
    apply H
    rw [triangle_eval,numTriangle_base,hp,map_zero]
  rw [← triangle_eval,h,map_zero]

end PeriodFactor.Numbers
