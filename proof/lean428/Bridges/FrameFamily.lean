import SystemBridge

/-! # The effective part of a tensor-closed class
Duals need not be effective. Only finite sums enter the capture proof.
-/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
variable {I : Type*} (p : RSys.Pred qbar I)
  {ι : Type} [DecidableEq ι] [Fintype ι]

def effective (X : RSys qbar I ι) : Prop := ∀ l, flat (X.P⁻¹).val l ∈ P

def entriesOf (X : RSys qbar I ι) : Subalgebra k ℂ :=
  Algebra.adjoin k (Set.range (flat (X.P⁻¹).val))

def CaptureBound : Prop :=
  ∀ A : Subalgebra k ℂ,
    (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (X : RSys qbar I n),
      p X → effective X → ∀ i j, (X.P⁻¹).val i j ∈ A) → AlgebraKZ ≤ A

structure FrameFamily : Prop where
  closed : p.TensorClosed
  comparison : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    (X : RSys qbar I n), p X → X.Generic
  bound : CaptureBound p

namespace FrameFamily
variable {p} {κ : Type} [DecidableEq κ] [Fintype κ]
  {X : RSys qbar I ι} {Y : RSys qbar I κ}

theorem combined (hx : effective X) (hy : effective Y) :
    effective (X.sum Y) ∧ entriesOf X ≤ entriesOf (X.sum Y) ∧
      entriesOf Y ≤ entriesOf (X.sum Y) := by
  refine ⟨?_,Algebra.adjoin_mono ?_,Algebra.adjoin_mono ?_⟩
  · rintro ⟨i|i,j|j⟩
    · exact hx (i,j)
    · exact P.zero_mem
    · exact P.zero_mem
    · exact hy (i,j)
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨(Sum.inl i,Sum.inl j),rfl⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨(Sum.inr i,Sum.inr j),rfl⟩

theorem eff_unit : effective (RSys.unit qbar I) := by
  intro l
  change (1 : Matrix Unit Unit ℂ) l.1 l.2 ∈ P
  simp

variable (F : FrameFamily p)
include F

def captured (F : FrameFamily p) : Subalgebra k ℂ where
  carrier := {z | ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n)
    (X : RSys qbar I n), p X ∧ effective X ∧ z ∈ entriesOf X}
  algebraMap_mem' c := ⟨Unit,inferInstance,inferInstance,RSys.unit qbar I,F.closed.unit,
    eff_unit,(entriesOf (RSys.unit qbar I)).algebraMap_mem c⟩
  zero_mem' := ⟨Unit,inferInstance,inferInstance,RSys.unit qbar I,F.closed.unit,
    eff_unit,(entriesOf (RSys.unit qbar I)).zero_mem⟩
  one_mem' := ⟨Unit,inferInstance,inferInstance,RSys.unit qbar I,F.closed.unit,
    eff_unit,(entriesOf (RSys.unit qbar I)).one_mem⟩
  add_mem' := by
    rintro x y ⟨a,d,f,X,h,e,u⟩ ⟨b,d',f',Y,k',e',v⟩
    obtain ⟨eff,i,j⟩ := combined e e'
    exact ⟨_,_,_,X.sum Y,F.closed.sum h k',eff,(entriesOf (X.sum Y)).add_mem (i u) (j v)⟩
  mul_mem' := by
    rintro x y ⟨a,d,f,X,h,e,u⟩ ⟨b,d',f',Y,k',e',v⟩
    obtain ⟨eff,i,j⟩ := combined e e'
    exact ⟨_,_,_,X.sum Y,F.closed.sum h k',eff,(entriesOf (X.sum Y)).mul_mem (i u) (j v)⟩

theorem exact_capture : F.captured = P := by
  apply le_antisymm
  · rintro z ⟨n,d,f,X,_,e,h⟩
    exact (Algebra.adjoin_le (by rintro _ ⟨l,rfl⟩; exact e l) : entriesOf X ≤ P) h
  · apply le_trans (le_of_eq exact_ring.symm)
    apply F.bound
    intro n d f X h e i j
    exact ⟨n,d,f,X,h,e,Algebra.subset_adjoin ⟨(i,j),rfl⟩⟩

theorem capture (a b c : P) :
    ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (X : RSys qbar I n),
      p X ∧ effective X ∧ ∀ w ∈ ({a,b,c} : Set P), (w:ℂ) ∈ entriesOf X := by
  have one (x : P) : (x:ℂ) ∈ F.captured := by rw [F.exact_capture]; exact x.property
  obtain ⟨_,_,_,X,h,e,u⟩ := one a
  obtain ⟨_,_,_,Y,k',e',v⟩ := one b
  obtain ⟨_,_,_,Z,l,e'',w⟩ := one c
  obtain ⟨ex,i,j⟩ := combined e e'
  obtain ⟨ey,m,r⟩ := combined ex e''
  refine ⟨_,_,_,(X.sum Y).sum Z,F.closed.sum (F.closed.sum h k') l,ey,?_⟩
  rintro _ (rfl|rfl|rfl)
  · exact m (i u)
  · exact m (j v)
  · exact r w

end FrameFamily
end NumericalBridge

