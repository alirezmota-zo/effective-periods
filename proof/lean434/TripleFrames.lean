import GlobalRows
import DyadicWeights
import PeriodFactor.MatrixOrbit

/-! # Three entries suffice for the numerical ring law -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion MvPolynomial Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
variable {I : Type} {Y : I → P → P}

structure JointFrame (Y : I → P → P) where
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  B : Matrix ι ι P
  G : Subgroup (Matrix ι ι ℂ)ˣ
  g : I → (Matrix ι ι ℂ)ˣ
  mem : ∀ i, g i ∈ G
  orbit : MatrixOrbit k (B.map P.val) G
  left : ∀ i, (B.map (Y i)).map P.val = (g i).val * (B.map P.val)
  q : I → Matrix ι ι k
  v : I → Matrix ι ι k
  w : ι → ℕ
  qv : ∀ i, q i * v i = 1
  vq : ∀ i, v i * q i = 1
  right : ∀ i, B.map (Y i) =
    B * (q i * diagonal (fun j => (2:k)^w j) * v i).map (algebraMap k P)

attribute [instance] JointFrame.finite JointFrame.dec

def TripleFrames (Y : I → P → P) : Prop :=
  ∀ a b c : P, ∃ R : JointFrame Y, ∃ e f h : R.ι × R.ι,
    flat R.B e = a ∧ flat R.B f = b ∧ flat R.B h = c

namespace JointFrame
variable (R : JointFrame Y)

theorem propagate (i : I) (p : MvPolynomial (R.ι × R.ι) k)
    (h : aeval (flat R.B) p = 0) : aeval (flat (R.B.map (Y i))) p = 0 := by
  refine (show Function.Injective P.val from fun _ _ e => Subtype.ext e) ?_
  rw [map_zero,comp_aeval_apply]
  have e := congrArg P.val h
  rw [map_zero,comp_aeval_apply] at e
  change aeval (flat ((R.B.map (Y i)).map P.val)) p = 0
  rw [R.left]
  exact R.orbit.generic _ (R.mem i) p e

theorem row {F : I → P →ₐ[k] P} (hy : ∀ i a, F i a = Y i a) (u : R.ι) :
    RowAction F (R.B u) R.q R.v R.w := by
  intro i j
  rw [hy]
  change R.B.map (Y i) u j = _
  rw [R.right,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply,Algebra.smul_def,mul_comm]

end JointFrame

namespace TripleFrames
variable (D : TripleFrames Y)

include D in
theorem constant (i : I) (t : k) : Y i (algebraMap k P t) = algebraMap k P t := by
  obtain ⟨R,e,_,_,he,_⟩ := D (algebraMap k P t) 0 0
  have h := R.propagate i (X e - C t) (by rw [map_sub,aeval_X,aeval_C,he,sub_self])
  rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at h
  exact (congrArg (Y i) he).symm.trans h

include D in
theorem add (i : I) (a b : P) : Y i (a+b) = Y i a + Y i b := by
  obtain ⟨R,e,f,h,rfl,rfl,hh⟩ := D a b (a+b)
  have v := R.propagate i (X h - (X e + X f))
    (by rw [map_sub,map_add,aeval_X,aeval_X,aeval_X,hh,sub_self])
  rw [map_sub,map_add,aeval_X,aeval_X,aeval_X,sub_eq_zero] at v
  exact (congrArg (Y i) hh).symm.trans v

include D in
theorem mul (i : I) (a b : P) : Y i (a*b) = Y i a * Y i b := by
  obtain ⟨R,e,f,h,rfl,rfl,hh⟩ := D a b (a*b)
  have v := R.propagate i (X h - X e * X f)
    (by rw [map_sub,map_mul,aeval_X,aeval_X,aeval_X,hh,sub_self])
  rw [map_sub,map_mul,aeval_X,aeval_X,aeval_X,sub_eq_zero] at v
  exact (congrArg (Y i) hh).symm.trans v

def hom (D : TripleFrames Y) (i : I) : P →ₐ[k] P where
  toFun := Y i
  map_zero' := by simpa only [map_zero] using D.constant i 0
  map_one' := by simpa only [map_one] using D.constant i 1
  map_mul' := D.mul i
  map_add' := D.add i
  commutes' := D.constant i

theorem rows (D : TripleFrames Y) : IntegralRows D.hom := by
  intro a _
  obtain ⟨R,e,_,_,he,_⟩ := D a 0 0
  exact ⟨R.ι,R.finite,R.dec,R.B e.1,R.q,R.v,R.w,e.2,he.symm,R.qv,R.vq,
    R.row (fun _ _ => rfl) _⟩
end TripleFrames
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.TripleFrames.rows
