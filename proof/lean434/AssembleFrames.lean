import TripleFrames

/-! # Gluing matrices without an assigned map on periods -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion MvPolynomial Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
variable {I : Type}

structure Block (I : Type) where
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  B : Matrix ι ι P
  G : Subgroup (Matrix ι ι ℂ)ˣ
  g : I → (Matrix ι ι ℂ)ˣ
  mem : ∀ i, g i ∈ G
  orbit : MatrixOrbit k (B.map P.val) G
  q : I → Matrix ι ι k
  v : I → Matrix ι ι k
  w : ι → ℕ
  qv : ∀ i, q i * v i = 1
  vq : ∀ i, v i * q i = 1
  agree : ∀ i, (B * (q i * diagonal (fun j => (2:k)^w j) * v i).map (algebraMap k P)).map
    P.val = (g i).val * B.map P.val

attribute [instance] Block.finite Block.dec


namespace Block
variable (B : Block I)
abbrev Index := B.ι × B.ι
def out (i : I) := B.B *
  (B.q i * diagonal (fun j => (2:k)^B.w j) * B.v i).map (algebraMap k P)

def Extends (C : Block I) : Prop := ∀ e : B.Index, ∃ f : C.Index,
  flat B.B e = flat C.B f ∧ ∀ i, flat (B.out i) e = flat (C.out i) f

theorem congruent (e f : B.Index) (h : flat B.B e = flat B.B f) (i : I) :
    flat (B.out i) e = flat (B.out i) f := by
  have a := B.orbit.generic _ (B.mem i) (X e - X f)
    (by rw [map_sub,aeval_X,aeval_X,sub_eq_zero]; exact congrArg P.val h)
  rw [map_sub,aeval_X,aeval_X,sub_eq_zero,← B.agree] at a
  exact Subtype.ext a
end Block

structure Blocks (I : Type) where
  J : Type
  R : J → Block I
  larger : ∀ j l, ∃ n, (R j).Extends (R n) ∧ (R l).Extends (R n)
  capture : ∀ a : P, ∃ j, ∃ e : (R j).Index, flat (R j).B e = a

namespace Blocks
variable (A : Blocks I)
def table (i : I) (a : P) : P :=
  flat ((A.R (A.capture a).choose).out i) (A.capture a).choose_spec.choose

theorem entry (i : I) (j : A.J) (e : (A.R j).Index) :
    A.table i (flat (A.R j).B e) = flat ((A.R j).out i) e := by
  let h := A.capture (flat (A.R j).B e)
  obtain ⟨n,left,right⟩ := A.larger h.choose j
  obtain ⟨a,ha,ea⟩ := left h.choose_spec.choose
  obtain ⟨b,hb,eb⟩ := right e
  exact (ea i).trans (((A.R n).congruent a b
    (ha.symm.trans (h.choose_spec.choose_spec.trans hb)) i).trans (eb i).symm)

theorem action (j : A.J) (i : I) :
    (A.R j).B.map (A.table i) = (A.R j).out i :=
  Matrix.ext fun u v => A.entry i j (u,v)

def joint (j : A.J) : JointFrame A.table where
  ι := (A.R j).ι
  B := (A.R j).B
  G := (A.R j).G
  g := (A.R j).g
  mem := (A.R j).mem
  orbit := (A.R j).orbit
  left := fun i => by rw [A.action]; exact (A.R j).agree i
  q := (A.R j).q
  v := (A.R j).v
  w := (A.R j).w
  qv := (A.R j).qv
  vq := (A.R j).vq
  right := A.action j

theorem triple : TripleFrames A.table := by
  intro a b c
  obtain ⟨j,e,rfl⟩ := A.capture a
  obtain ⟨l,f,rfl⟩ := A.capture b
  obtain ⟨m,h,rfl⟩ := A.capture c
  obtain ⟨n,ej,el⟩ := A.larger j l
  obtain ⟨s,en,em⟩ := A.larger n m
  obtain ⟨u,hu,_⟩ := ej e
  obtain ⟨v,hv,_⟩ := el f
  obtain ⟨u',hu',_⟩ := en u
  obtain ⟨v',hv',_⟩ := en v
  obtain ⟨w,hw,_⟩ := em h
  exact ⟨A.joint s,u',v',w,(hu.trans hu').symm,(hv.trans hv').symm,hw.symm⟩

def F := A.triple.hom
theorem rows : IntegralRows A.F := A.triple.rows
end Blocks
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.Blocks.rows
