import SystemScale
import NamedOrbit
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The two named comparisons determine the Tate action as well -/
noncomputable section
namespace PeriodFactor.Numbers
open Matrix FiniteMotion NumericalBridge.OddReflection
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000

variable {I : Type} {A : Blocks I} {base : I}

theorem Observed.names (L : Observed A base w₂ logB) (Z : Observed A base w zetaB) :
    NamedOrbit A.F base := by
  constructor
  · refine ⟨L.q,L.v,L.X.group,L.qv,L.vq,L.qb,L.vb,L.row 0 _ ?_,
      L.orbit,L.stable,L.sign _ ?_,L.lift⟩
    · intro j
      fin_cases j <;> simp [logB,period,N₂,w₂]
    · unfold S₂
      congr 1
      funext i
      fin_cases i <;> norm_num [w₂]
  · refine ⟨Z.q,Z.v,Z.X.group,Z.qv,Z.vq,Z.qb,Z.vb,Z.row 0 _ ?_,
      Z.orbit,Z.stable,Z.sign _ ?_,Z.lift⟩
    · intro j
      fin_cases j <;> simp [zetaB,period,N,w,cornerEight_val]
    · unfold S
      congr 1
      funext i
      fin_cases i <;> norm_num [w]

theorem Observed.tate (L : Observed A base w₂ logB) (i : I) :
    A.F i tau = 2*tau := by
  let U := L.q i * diagonal (fun a => (2:k)^w₂ a) * L.v i
  let M := U.map (algebraMap k ℂ)
  have ht : U.trace = 1+2 := by
    unfold U
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,L.vq,Matrix.one_mul]
    simp [Matrix.trace,Fin.sum_univ_succ,w₂]
  have tr : M 0 0 + M 1 1 = 1+2 := by
    have e := congrArg (algebraMap k ℂ) ht
    simpa [Matrix.trace,Fin.sum_univ_succ,M,map_ofNat] using! e
  have h00 : L.entry 0 0 = 1 := Subtype.ext ((L.value 0 0).trans
    (by simp [logB,period,w₂,N₂]))
  have h10 : L.entry 1 0 = 0 := Subtype.ext ((L.value 1 0).trans
    (by simp [logB,period,w₂,N₂]))
  have h11 : L.entry 1 1 = tau := Subtype.ext ((L.value 1 1).trans
    (by simp [logB,period,w₂,N₂]))
  have eval (a b : Fin 2) : P.val (A.F i (L.entry a b)) = (logB * M) a b :=
    L.translated _ _ i
  have z := eval 1 0
  rw [h10,map_zero,map_zero] at z
  have hn : M 1 0 = 0 := by
    apply (mul_eq_zero.mp (show (tau:ℂ) * M 1 0 = 0 by
      simpa [Matrix.mul_apply,Fin.sum_univ_succ,logB,period,w₂,N₂] using z.symm)).resolve_left
    exact tau_cne
  have o := eval 0 0
  rw [h00,map_one,map_one] at o
  have ho : M 0 0 = 1 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,logB,period,w₂,N₂,hn] using o.symm
  rw [ho] at tr
  have tt := add_left_cancel tr
  have r := eval 1 1
  rw [h11] at r
  refine (show Function.Injective P.val from fun _ _ e => Subtype.ext e) ?_
  rw [r,map_mul,map_ofNat]
  simp [logB,period,w₂,N₂,Matrix.mul_apply,Fin.sum_univ_succ,tt,mul_comm]

end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.Observed.tate
#print axioms PeriodFactor.Numbers.Observed.names
