import DenseEuler
import GlobalRows
import RowControl

/-! # Finite row data for both mixed algebras at parameter two -/
noncomputable section
namespace PeriodFactor.Numbers
open Matrix Polynomial Moving NumericalBridge
open NumericalBridge.EulerGap
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

variable {I : Type} {F : I → P →ₐ[k] P} {base : I}
  {J : Type} {big : Bool} {s : ℕ} {x : J → P}

structure JointRows (F : I → P →ₐ[k] P) (base : I) (big : Bool) (s : ℕ) (x : J → P) where
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  A : Matrix ι ι ℂ
  N : Matrix ι ι ℂ
  V : Matrix ι ι ℂ
  w : ι → ℕ
  o : J → ι
  j : J → ι
  r : J → ι → P
  q : I → Matrix ι ι k
  v : I → Matrix ι ι k
  sha : Shape w A
  shn : Shape w N
  smallA : ∀ a b, A a b ∈ lowerWeights {(tau:ℂ)} (raw big) s
  smallN : Below (lowerWeights {(tau:ℂ)} (raw big) s) w (s+1) N
  inverse : V * (A*N) = 1
  zero : ∀ a, w (o a) = 0
  gap : ∀ a, w (j a) = s+1
  value : ∀ a, r a (j a) = x a
  row : ∀ a l, (r a l:ℂ) = N (o a) l
  inside : ∀ a l, (r a l:ℂ) ∈ baseAlg big
  qv : ∀ i, q i * v i = 1
  vq : ∀ i, v i * q i = 1
  qb : q base = 1
  vb : v base = 1
  action : ∀ a, RowAction F (r a) q v w
  points : DenseEuler.Covers (A*N) V q v

attribute [instance] JointRows.finite JointRows.dec

def MixedRows (F : I → P →ₐ[k] P) (base : I) : Prop :=
  ∀ big s (J : Type) [Fintype J] (x : J → P), (∀ a, (x a:ℂ) ∈ raw big s) →
    Nonempty (JointRows F base big s x)

namespace JointRows
variable (R : JointRows F base big s x) (T : I → Grading k P)
    (hf : ∀ i a, ((T i).H a).eval 2 = F i a)

include hf in
theorem based (a : J) : BasedRow (T base) (R.r a) R.w (R.o a) := by
  refine ⟨R.zero a,Subtype.ext ((R.row a _).trans (R.shn.diag _)),?_,?_⟩
  · intro l hl h
    apply Subtype.ext
    rw [R.row]
    exact R.shn.zero _ _ h.symm (by rw [hl]; exact Nat.zero_le _)
  · intro l
    apply (T base).monomial_of_doubling (hf base)
    rw [R.action a base l,R.qb,R.vb,Matrix.one_mul,Matrix.mul_one]
    rw [Finset.sum_eq_single l]
    · simp [Algebra.smul_def,map_ofNat]
    · intro j _ hj
      simp [diagonal_apply_ne _ hj]
    · simp

include hf in
theorem top (i : I) (a : J) :
    topVector (T base) (fun z => (T z).H) s x i a =
      ((response (K := k) R.w (R.q i) (R.v i) (R.o a) (R.j a) : k) : ℂ) := by
  have e := (R.based T hf a).read _ _ (hf i) (R.qv i) (R.vq i) (R.action a i)
    (R.j a) (by rw [R.gap]; omega)
  rw [R.gap,R.value] at e
  unfold topVector
  rw [e]
  rfl

end JointRows

namespace MixedRows
variable (M : MixedRows F base) (T : I → Grading k P)
  (hf : ∀ i a, ((T i).H a).eval 2 = F i a)
include M hf
theorem detection (b : Bool) : MatrixDetection b (T base) (fun i => (T i).H) := by
  intro n J _ x hx
  obtain ⟨R⟩ := M b n J x hx
  refine ⟨R.ι,R.finite,R.dec,R.A,R.N,R.V,R.w,R.o,R.j,R.sha,R.shn,R.smallA,R.smallN,R.inverse,?_,?_,?_⟩
  · intro u
    rw [R.gap,R.zero,zero_add]
  · intro u
    rw [← R.row,R.value]
  · have eq : topVector (T base) (fun i => (T i).H) n x =
        (fun i u => ((response (K := k) R.w (R.q i) (R.v i) (R.o u) (R.j u) : k) : ℂ)) :=
      funext fun i => funext (R.top T hf i)
    rw [eq]
    exact DenseEuler.response_mem (u := R.q) (z := R.v) R.w R.o R.j R.points

theorem paths (ht : ∀ i, F i tau = 2*tau)
    (hb : ∀ a ∈ integralInputs, ∃ V : Submodule k P, FiniteDimensional k V ∧
        ∀ i, Grading.tangent (T i).H a ∈ V) :
    MatrixPaths (T base) (fun i => (T i).H) := by
  have tt (i : I) := (T i).monomial_of_doubling (hf i) (a:=tau) (j:=1)
    (by rw [pow_one]; exact ht i)
  refine ⟨tt _,fun i => (T i).one,tt,hb,?_,?_,M.detection T hf⟩
  · intro n a ha
    obtain ⟨R⟩ := M true n Unit (fun _ => a) (fun _ => ha)
    have h := (R.based T hf ()).grade (R.j ())
    rw [R.gap,R.value] at h
    exact h
  · intro b n a ha s i
    obtain ⟨R⟩ := M b n Unit (fun _ => a) (fun _ => ha)
    have h := (R.based T hf ()).invariant (R.inside ()) _ _ (hf i)
      (R.qv i) (R.vq i) (R.action () i) (R.j ()) (s+1)
    rw [R.value] at h
    exact h

end MixedRows
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.MixedRows.paths
