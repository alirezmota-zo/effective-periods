import OddReflection
import DenseEuler
import GlobalRows
import RowControl
import RawTarget
import PeriodFactor.ConcreteEight

/-! # Recovering the three named responses from the two numerical reflections

The distinguished specialization diagonalizes the row. Each nonzero complex
response then survives at some algebraic specialization of the joint tuple.
The three specializations need not coincide.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Moving Matrix
open NumericalBridge.EulerGap NumericalBridge.DenseEuler NumericalBridge.OddReflection

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

structure ReflectionRows {I : Type} (F : I → P →ₐ[k] P) (base : I) : Prop where
  log : ∃ q v : I → Matrix (Fin 2) (Fin 2) k,
    (∀ i, q i * v i = 1) ∧ (∀ i, v i * q i = 1) ∧ q base = 1 ∧ v base = 1 ∧
    RowAction F ![1,logTwo] q v w₂ ∧ Covers logG logG q v
  zeta : ∃ q v : I → Matrix (Fin 3) (Fin 3) k,
    (∀ i, q i * v i = 1) ∧ (∀ i, v i * q i = 1) ∧ q base = 1 ∧ v base = 1 ∧
    RowAction F ![1,zetaThree,cornerEight] q v w ∧ Covers zetaG zetaG q v

namespace ReflectionRows

variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {F : I → P →ₐ[k] P} {base : I}

private theorem nonzero_sample {q v : I → Matrix ι ι k} {g : Matrix ι ι ℂ}
    {weight : ι → ℕ} {o j : ι} (h : Covers g g q v)
    (hn : response weight g g o j ≠ 0) :
    ∃ i, response weight (q i) (v i) o j ≠ 0 := by
  by_contra! hh
  have hm := response_mem weight (fun _ : Unit => o) (fun _ => j) h
  have hz : (fun _ : Unit => response weight g g o j) ∈ (⊥ : Submodule ℂ (Unit → ℂ)) := by
    refine (Submodule.span_le.mpr ?_) hm
    rintro _ ⟨i,rfl⟩
    apply (Submodule.mem_bot ℂ).mpr
    funext u
    simp [hh i]
  exact hn (congrFun ((Submodule.mem_bot ℂ).mp hz) ())

private theorem from_row (T : I → Grading k P) (hf : ∀ i a, ((T i).H a).eval 2 = F i a)
    {r : ι → P} {q v : I → Matrix ι ι k} {g : Matrix ι ι ℂ} {weight : ι → ℕ}
    (hq : ∀ i, q i * v i = 1) (hv : ∀ i, v i * q i = 1)
    (bq : q base = 1) (bv : v base = 1)
    (hr : RowAction F r q v weight) (h : Covers g g q v)
    {o j : ι} (hz : weight o = 0) (ho : r o = 1) (hu : ∀ l, weight l = 0 → l = o)
    (hn : response weight g g o j ≠ 0) {s : ℕ} (he : s+1 = weight j) :
    Responds (T base) (fun i => (T i).H) s (r j) := by
  have B : BasedRow (T base) r weight o := by
    refine ⟨hz,ho,fun l hl ne => (ne (hu l hl)).elim,?_⟩
    intro l
    apply (T base).monomial_of_doubling (hf base)
    rw [hr base l,bq,bv,Matrix.one_mul,Matrix.mul_one]
    simp [diagonal_apply,ite_smul]
    rw [Algebra.smul_def,map_pow,map_ofNat]
  obtain ⟨i,hi⟩ := nonzero_sample h hn
  refine ⟨i,?_⟩
  rw [he,B.read (q i) (v i) (hf i) (hq i) (hv i) (hr i) j (he ▸ Nat.succ_pos s)]
  exact (map_ne_zero_iff (algebraMap k P) (algebraMap k P).injective).mpr hi

theorem responses (R : ReflectionRows F base) (T : I → Grading k P)
    (hf : ∀ i a, ((T i).H a).eval 2 = F i a) :
    ThreeResponses (T base) (fun i => (T i).H) := by
  obtain ⟨a,b,ha,hb,ba,bb,rl,cl⟩ := R.log
  obtain ⟨q,v,hq,hv,bq,bv,rz,cz⟩ := R.zeta
  have u₂ : ∀ l, w₂ l = 0 → l = 0 := by decide
  have u : ∀ l, w l = 0 → l = 0 := by decide
  refine ⟨?_,?_,?_⟩
  · exact from_row T hf ha hb ba bb rl cl rfl rfl u₂ log_nonzero (s := 0) rfl
  · exact from_row T hf hq hv bq bv rz cz rfl rfl u zeta_nonzero.1 (s := 2) rfl
  · have hd : Responds (T base) (fun i => (T i).H) 7 cornerEight :=
      from_row T hf hq hv bq bv rz cz rfl rfl u zeta_nonzero.2.2 (s := 7) rfl
    obtain ⟨i,hi⟩ := hd
    refine ⟨i,fun e => hi ?_⟩
    rw [cornerEight,← Algebra.smul_def,map_smul,e,smul_zero]

end ReflectionRows
end PeriodFactor.Numbers

#check PeriodFactor.Numbers.ReflectionRows.responses
#print axioms PeriodFactor.Numbers.ReflectionRows.responses
