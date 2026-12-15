import PeriodFactor.PeriodDrift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-! # A central translation using only a matrix at 2 and its conjugate -/
noncomputable section
namespace PeriodFactor.OneScale
variable {H ι : Type*} [Group H] {T X Z : H → ι → ℂ} {u v p q : H}
    {a b c a' b' c' : ℂ}

structure Scale (T X Z : H → ι → ℂ) (u : H) (a b c : ℂ) : Prop where
  t : ∀ g l, T (u*g) l = 256 * T g l
  x : ∀ g l, X (u*g) l = 32 * X g l + 224 * a * T g l
  z : ∀ g l, Z (u*g) l = Z g l + 31 * b * X g l + c * T g l

structure Shear (T X Z : H → ι → ℂ) (p : H) (a b c : ℂ) : Prop where
  t : ∀ g l, T (p*g) l = T g l
  x : ∀ g l, X (p*g) l = X g l + a * T g l
  z : ∀ g l, Z (p*g) l = Z g l + b * X g l + c * T g l

theorem pair (U : Scale T X Z u a b c) (V : Scale T X Z v a' b' c') :
    ∃ d, Shear T X Z (v⁻¹*u) (7*(a-a')) (31*(b-b')) d := by
  let y := v⁻¹*u
  have he (g : H) : v*(y*g) = u*g := by rw [← mul_assoc,show v*y = u from mul_inv_cancel_left _ _]
  have ht (g : H) (l : ι) : T (y*g) l = T g l := by
    have E := congrArg (fun w => T w l) (he g)
    rw [V.t,U.t] at E
    exact mul_left_cancel₀ (by norm_num : (256:ℂ) ≠ 0) E
  have hx (g : H) (l : ι) : X (y*g) l = X g l + 7*(a-a') * T g l := by
    have E := congrArg (fun w => X w l) (he g)
    rw [V.x,U.x,ht] at E
    linear_combination (1/32:ℂ) * E
  refine ⟨c-c'-31*b'*(7*(a-a')),ht,hx,fun g l => ?_⟩
  have E := congrArg (fun w => Z w l) (he g)
  rw [V.z,U.z,ht,hx] at E
  change Z (y*g) l = _
  linear_combination E

theorem rescale (U : Scale T X Z u a b c) (P : Shear T X Z p a' b' c') :
    ∃ d, Shear T X Z (u⁻¹*p*u) (8*a') (32*b') d := by
  let y := u⁻¹*p*u
  have he (g : H) : u*(y*g) = p*(u*g) := by dsimp [y]; group
  have ht (g : H) (l : ι) : T (y*g) l = T g l := by
    have E := congrArg (fun w => T w l) (he g)
    rw [U.t,P.t,U.t] at E
    exact mul_left_cancel₀ (by norm_num : (256:ℂ) ≠ 0) E
  have hx (g : H) (l : ι) : X (y*g) l = X g l + 8*a' * T g l := by
    have E := congrArg (fun w => X w l) (he g)
    rw [U.x,P.x,U.x,U.t,ht] at E
    linear_combination (1/32:ℂ) * E
  refine ⟨224*b'*a+256*c'-31*b*(8*a'),ht,hx,fun g l => ?_⟩
  have E := congrArg (fun w => Z w l) (he g)
  rw [U.z,P.z,U.z,U.x,U.t,ht,hx] at E
  change Z (y*g) l = _
  linear_combination E

theorem bracket (P : Shear T X Z p a b c) (Q : Shear T X Z q a' b' c') :
    ∃ w, (∀ l, T w l = T 1 l) ∧ (∀ l, X w l = X 1 l) ∧
      ∀ l, Z w l - Z 1 l = (a*b' - b*a') * T 1 l := by
  let g := (p*q)⁻¹
  have e : p*(q*g) = 1 := by rw [← mul_assoc]; exact mul_inv_cancel _
  refine ⟨q*(p*g),fun l => ?_,fun l => ?_,fun l => ?_⟩
  · rw [← e,Q.t,P.t,P.t,Q.t]
  · rw [← e,Q.x,P.x,P.t,P.x,Q.x,Q.t]
    ring
  · rw [← e,Q.z,P.z,P.x,P.t,P.z,Q.z,Q.x,Q.t,P.t,Q.t]
    ring

theorem central (U : Scale T X Z u a b c) (V : Scale T X Z v a' b' c') :
    ∃ w, (∀ l, T w l = T 1 l) ∧ (∀ l, X w l = X 1 l) ∧
      ∀ l, Z w l - Z 1 l = 5208 * (a-a') * (b-b') * T 1 l := by
  obtain ⟨_,P⟩ := pair U V
  obtain ⟨_,Q⟩ := rescale U P
  obtain ⟨w,hw,hx,hz⟩ := bracket P Q
  refine ⟨w,hw,hx,fun l => ?_⟩
  rw [hz]
  ring

end PeriodFactor.OneScale

namespace PeriodFactor.Numbers
open ComplexConjugate
theorem single_displacement :
    5208 * (ratio zetaThree 3 - conj (ratio zetaThree 3)) *
      (ratio zetaFive 5 - conj (ratio zetaFive 5)) * (tau:ℂ)^8 =
      20832 * (zetaThree:ℂ) * (zetaFive:ℂ) := by
  linear_combination (217/37:ℂ) * SeedMotion.displacement

theorem single_displacement_ne : 20832 * (zetaThree:ℂ) * (zetaFive:ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) nz3) nz5

end PeriodFactor.Numbers
