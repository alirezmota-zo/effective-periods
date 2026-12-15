import EulerGap
import PeriodFactor.OddCore
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Odd reflection on a real normalized comparison

The sign involution acts on a column of weight n by (-1)^n. Complex
conjugation has the same effect on the row scales of the comparison.
Their combined action in the column basis forgets the even corner.
-/
noncomputable section
namespace NumericalBridge.OddReflection
open Matrix ComplexConjugate EulerGap
open PeriodFactor.Numbers
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 210000

section General
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def period (w : ι → ℕ) (t : ℂ) (A : Matrix ι ι ℂ) :=
  diagonal (fun i => t^(w i)) * A

theorem conjugation (w : ι → ℕ) (t : ℂ) (A M S : Matrix ι ι ℂ)
    (ht : t ≠ 0) (hc : conj t = -t) (hA : A.map conj = A)
    (hM : A * M = 1) (hs : S = diagonal (fun i => (-1:ℂ)^(w i))) :
    let B := period w t A
    B⁻¹ * (B * S * B⁻¹).map conj * B = (M*S*A)*S*(M*S*A) := by
  let B := period w t A
  let V := M*S*A
  let L := B*S*B⁻¹
  let D := diagonal (fun i => t^(w i))
  have uD : IsUnit D := by
    apply Matrix.isUnit_diagonal.mpr
    apply IsUnit.of_mul_eq_one (fun i => (t^(w i))⁻¹)
    funext i
    exact mul_inv_cancel₀ (pow_ne_zero _ ht)
  have uB : IsUnit B := uD.mul (IsUnit.of_mul_eq_one _ hM)
  have inv := B.isUnit_iff_isUnit_det.mp uB
  have r : S.map conj = S := by
    rw [hs,diagonal_map (map_zero conj)]
    simp
  have s2 : S*S = 1 := by
    rw [hs,diagonal_mul_diagonal]
    simp only [← mul_pow,neg_mul_neg,one_mul,one_pow,diagonal_one]
  have bar : B.map conj = S * B := by
    rw [show B = D*A from rfl,Matrix.map_mul,hA,← Matrix.mul_assoc]
    unfold D
    rw [diagonal_map (map_zero conj),hs,diagonal_mul_diagonal]
    simp only [map_pow,hc,← mul_pow,neg_one_mul]
  have v : B*V = S*B := by
    change D*A*(M*S*A) = S*(D*A)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc D A M,
      hM,Matrix.mul_one,← Matrix.mul_assoc S D A]
    rw [hs,(Matrix.commute_diagonal _ _).eq]
  have vv : B*V*V = B := by
    rw [v,Matrix.mul_assoc,v,← Matrix.mul_assoc,s2,Matrix.one_mul]
  have e : L*B = B*S := by
    rw [show L = B*S*B⁻¹ from rfl,Matrix.mul_assoc,B.nonsing_inv_mul inv,Matrix.mul_one]
  have f : L.map conj * (B*V) = B*V*S := by
    have z := congrArg (fun C : Matrix ι ι ℂ => C.map conj) e
    try dsimp only at z
    simp only [Matrix.map_mul] at z
    rw [r,bar,← v] at z
    exact z
  change B⁻¹ * L.map conj * B = V*S*V
  rw [Matrix.mul_assoc]
  calc
    _ = B⁻¹ * (L.map conj * (B*V*V)) := by rw [vv]
    _ = B⁻¹ * (B*V*S*V) := by rw [← Matrix.mul_assoc (L.map conj),f]
    _ = V*S*V := by
      rw [← Matrix.mul_assoc B⁻¹ (B*V*S) V,← Matrix.mul_assoc B⁻¹ (B*V) S,
        ← Matrix.mul_assoc B⁻¹ B V,B.nonsing_inv_mul inv,Matrix.one_mul]

end General

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
def w : Fin 3 → ℕ := ![0,3,8]
def N (x y d : ℂ) : Mat := !![1,x,d;0,1,y;0,0,1]
def Ninv (x y d : ℂ) : Mat := !![1,-x,x*y-d;0,1,-y;0,0,1]
def S : Mat := diagonal ![1,-1,1]

def g (x y d : ℂ) : Mat :=
  (Ninv x y d * S * N x y d) * S * (Ninv x y d * S * N x y d)

theorem invert (x y d : ℂ) : N x y d * Ninv x y d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N,Ninv,Matrix.mul_apply,Fin.sum_univ_succ]

theorem N_inv (x y d : ℂ) : (N x y d)⁻¹ = Ninv x y d :=
  Matrix.inv_eq_right_inv (invert x y d)

theorem g_eq (x y d : ℂ) : g x y d = !![1,4*x,8*x*y;0,-1,-4*y;0,0,1] := by
  have a : Ninv x y d * S * N x y d = !![1,2*x,2*x*y;0,-1,-2*y;0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [S,N,Ninv,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply] <;> simp
    all_goals ring
  rw [g,a]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [S,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply] <;> simp
  all_goals ring

theorem involution (x y d : ℂ) : g x y d * g x y d = 1 := by
  rw [g_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

theorem entries (x y d : ℂ) :
    response w (g x y d) (g x y d) 0 1 = -12*x ∧
    response w (g x y d) (g x y d) 1 2 = -20*y ∧
    response w (g x y d) (g x y d) 0 2 = 16*x*y := by
  rw [g_eq]
  simp only [response,euler,w,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply,Matrix.sub_apply]
  simp
  refine ⟨?_,?_,?_⟩ <;> ring

theorem g_conjugate (t x y d : ℂ) (ht : t ≠ 0) (hc : conj t = -t)
    (hx : conj x = x) (hy : conj y = y) (hd : conj d = d) :
    let B := period w t (N x y d)
    B⁻¹ * (B*S*B⁻¹).map conj * B = g x y d := by
  apply conjugation w t _ _ _ ht hc _ (invert x y d)
  · apply congrArg diagonal
    funext i
    fin_cases i <;> norm_num [w]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [N,hx,hy,hd]

theorem g_independent (x y d d' : ℂ) : g x y d = g x y d' := by
  rw [g_eq,g_eq]

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ
def w₂ : Fin 2 → ℕ := ![0,1]
def N₂ (x : ℂ) : Mat₂ := !![1,x;0,1]
def Ninv₂ (x : ℂ) : Mat₂ := !![1,-x;0,1]
def S₂ : Mat₂ := diagonal ![1,-1]

def g₂ (x : ℂ) : Mat₂ :=
  (Ninv₂ x * S₂ * N₂ x) * S₂ * (Ninv₂ x * S₂ * N₂ x)

theorem invert₂ (x : ℂ) : N₂ x * Ninv₂ x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N₂,Ninv₂,Matrix.mul_apply,Fin.sum_univ_succ]

theorem N₂_inv (x : ℂ) : (N₂ x)⁻¹ = Ninv₂ x :=
  Matrix.inv_eq_right_inv (invert₂ x)

theorem g₂_eq (x : ℂ) : g₂ x = !![1,4*x;0,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [g₂,S₂,N₂,Ninv₂,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply] <;> simp
  all_goals ring

theorem involution₂ (x : ℂ) : g₂ x * g₂ x = 1 := by
  rw [g₂_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]

theorem entry₂ (x : ℂ) : response w₂ (g₂ x) (g₂ x) 0 1 = -4*x := by
  rw [g₂_eq]
  simp only [response,euler,w₂,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply,Matrix.sub_apply]
  simp

theorem g₂_conjugate (t x : ℂ) (ht : t ≠ 0) (hc : conj t = -t) (hx : conj x = x) :
    let B := period w₂ t (N₂ x)
    B⁻¹ * (B*S₂*B⁻¹).map conj * B = g₂ x := by
  apply conjugation w₂ t _ _ _ ht hc _ (invert₂ x)
  · apply congrArg diagonal
    funext i
    fin_cases i <;> norm_num [w₂]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [N₂,hx]

private theorem tau_ne : (tau : ℂ) ≠ 0 := fun h => tau_ne_zero (Subtype.ext h)
private theorem tau_bar : conj (tau : ℂ) = -(tau : ℂ) := by
  simp only [coe_tau,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,mul_neg]

def zetaG := g (zetaThree:ℂ) (zetaFive:ℂ) (-(zeta35:ℂ)/5)
def zetaB := period w (tau:ℂ) (N (zetaThree:ℂ) (zetaFive:ℂ) (-(zeta35:ℂ)/5))

theorem zeta_conjugate :
    zetaB⁻¹ * (zetaB*S*zetaB⁻¹).map conj * zetaB = zetaG := by
  apply g_conjugate _ _ _ _ tau_ne tau_bar real3 real5
  rw [← PeriodFactor.Harmonic.Z_35,map_div₀,map_neg,Complex.conj_ofReal,map_ofNat]

theorem zeta_nonzero :
    response w zetaG zetaG 0 1 ≠ 0 ∧ response w zetaG zetaG 1 2 ≠ 0 ∧
    response w zetaG zetaG 0 2 ≠ 0 := by
  unfold zetaG
  obtain ⟨a,b,c⟩ := entries (zetaThree:ℂ) (zetaFive:ℂ) (-(zeta35:ℂ)/5)
  rw [a,b,c]
  exact ⟨mul_ne_zero (by norm_num) nz3,mul_ne_zero (by norm_num) nz5,
    mul_ne_zero (mul_ne_zero (by norm_num) nz3) nz5⟩

private theorem log_real : (logTwo : ℂ) = (Real.log 2 : ℝ) := by
  rw [coe_logTwo,Complex.ofReal_log (by norm_num),Complex.ofReal_ofNat]

def logG := g₂ (logTwo:ℂ)
def logB := period w₂ (tau:ℂ) (N₂ (logTwo:ℂ))

theorem log_conjugate :
    logB⁻¹ * (logB*S₂*logB⁻¹).map conj * logB = logG := by
  apply g₂_conjugate _ _ tau_ne tau_bar
  rw [log_real,Complex.conj_ofReal]

theorem log_nonzero : response w₂ logG logG 0 1 ≠ 0 := by
  rw [logG,entry₂,log_real]
  exact mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne')

#print axioms zeta_conjugate
#print axioms zeta_nonzero
#print axioms log_conjugate
#print axioms log_nonzero

end NumericalBridge.OddReflection

