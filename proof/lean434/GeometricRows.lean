import GradedSums
import GradedStage
import ArithmeticSource
import TypeEffective
import CountCM
import CountPeriods

/-! # Individual geometric inputs and countable numerical tests -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Exponential
open EulerGap Depth.Ordinary NumberField
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
variable {p : RSys.Pred qbar HT}

structure GeoRow (p : RSys.Pred qbar HT) (big : Bool) (n : ℕ) (x : ℂ) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  N : Matrix ι ι ℂ
  w : ι → ℕ
  o : ι
  j : ι
  shape : Shape w N
  below : Below (lowerWeights {(tau:ℂ)} (raw big) n) w (n+1) N
  start : w o = 0
  finish : w j = n+1
  value : N o j = x
  inside : ∀ l, N o l ∈ baseAlg big
  place : Graded p w (MixedOrbit.D w * N)
attribute [instance] GeoRow.fin GeoRow.dec
structure Geometry (p : RSys.Pred qbar HT) where
  tensor : p.TensorClosed
  comparison : ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (X : RSys qbar HT ι), p X → X.ArchComparison
  reverse : ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (X : RSys qbar HT ι), p X →
    X.F id 0 = ⊤ → effective X
  single : ∀ x : P, ∃ c : Cell, p c.X ∧ ∃ u v : c.ι, c.sys.B u v = P.val x
  cm : ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ m : CMType K, ∃ c : Cell, p c.X ∧ CMGeometry.Models c.X m
  log : ∀ x : ℂ, IsAlgebraic ℚ (Complex.exp x) → p (TMatrix.step 0 x).toSys
  path : ∀ n : ℕ, p (Depth.Ordinary.adapted (n+1)).toSys
  segment : ∀ n x, x ∈ segmentsAt (n+1) → GeoRow p true n x

namespace Geometry
variable (H : Geometry p)
def family : FrameFamily p where
  closed := H.tensor
  comparison := fun _ _ _ X h => (H.comparison X h).generic
  bound := by
    intro S hs
    rw [show AlgebraKZ = P from exact_ring]
    intro x hx
    obtain ⟨c,hc,u,v,he⟩ := H.single ⟨x,hx⟩
    change (c.X.P⁻¹).val u v = x at he
    rw [← he]
    exact hs _ hc (H.reverse _ hc c.stage.F_zero) u v

def linked : Graded p w zetaB := Graded.linked H.family (H.path 7)
def logs (x : ℂ) (h : IsAlgebraic ℚ (Complex.exp x)) :
    Graded p w₂ (MixedOrbit.D w₂ * N₂ x) := Graded.log_frame H.tensor x (H.log x h)
def associator (n : ℕ) : Graded p deg (MixedOrbit.D deg * signedN (n+1)) :=
  Graded.signed H.tensor (H.path n)
def two : Graded p w₂ logB :=
  H.logs (logTwo:ℂ) (by
    rw [coe_logTwo,Complex.exp_log (by norm_num : (2:ℂ) ≠ 0)]
    simpa using (isAlgebraic_rat ℚ (A := ℂ) 2))

def logRow (big : Bool) (x : ℂ) (h : IsAlgebraic ℚ (Complex.exp x)) : GeoRow p big 0 x where
  ι := Fin 2
  N := N₂ x
  w := w₂
  o := 0
  j := 1
  shape := by
    constructor
    · intro i; fin_cases i <;> rfl
    intro i j he hl
    fin_cases i <;> fin_cases j <;> simp_all [w₂,N₂]
  below := fun _ _ ht hu => by omega
  start := rfl
  finish := rfl
  value := rfl
  inside i := by
    fin_cases i
    · exact (baseAlg big).one_mem
    exact raw_base big 0 (show x ∈ raw big 0 from Or.inl ⟨rfl,h⟩)
  place := H.logs x h

include H in
theorem row (big : Bool) (n : ℕ) (x : ℂ) (h : x ∈ raw big n) :
    Nonempty (GeoRow p big n x) := by
  rcases h with ⟨rfl,hx⟩ | ⟨d,m,hp,hl,hs,rfl⟩ | ⟨rfl,hx⟩
  · exact ⟨H.logRow big x hx⟩
  · obtain ⟨j,hj,he⟩ := signed_raw m hp hl hs
    exact ⟨{ ι := OAI.NumberTheory.Transcendence.Curves.Word Bool (n+1)
             N := signedN (n+1)
             w := deg
             o := origin _
             j := j
             shape := signed_shape _
             below := signed_below _ _ _
             start := rfl
             finish := hj
             value := he
             inside := fun l => signed_entries _ l _
             place := H.associator n }⟩
  exact ⟨H.segment n x hx⟩
end Geometry

structure Test where
  big : Bool
  n : ℕ
  len : ℕ
  x : Fin len → P
  hx : ∀ i, (x i:ℂ) ∈ raw big n

instance : Countable Test := by
  letI : Countable P := count_periods
  let f (t : Test) : Bool × ℕ × (Σ m, Fin m → P) := (t.big,t.n,⟨t.len,t.x⟩)
  apply Function.Injective.countable (f := f)
  rintro ⟨b,n,m,x,hx⟩ ⟨c,u,k,y,hy⟩ e
  simp only [f,Prod.mk.injEq,Sigma.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,he⟩ := e
  cases eq_of_heq he
  rfl

structure Joint (p : RSys.Pred qbar HT) (t : Test) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  N : Matrix ι ι ℂ
  w : ι → ℕ
  o : Fin t.len → ι
  j : Fin t.len → ι
  shape : Shape w N
  below : Below (lowerWeights {(tau:ℂ)} (raw t.big) t.n) w (t.n+1) N
  start : ∀ i, w (o i) = 0
  finish : ∀ i, w (j i) = t.n+1
  value : ∀ i, N (o i) (j i) = (t.x i:ℂ)
  inside : ∀ i l, N (o i) l ∈ baseAlg t.big
  frame : Graded p w (MixedOrbit.D w * N)
attribute [instance] Joint.fin Joint.dec

namespace Geometry
variable (H : Geometry p)
include H in
theorem join (t : Test) : Nonempty (Joint p t) := by
  classical
  rcases t with ⟨big,n,q,x,hx⟩
  let J := Fin q
  let W (j : J) := (H.row big n (x j) (hx j)).some
  let ι := Σ j : J, (W j).ι
  let w : ι → ℕ := fun i => (W i.1).w i.2
  let N : Matrix ι ι ℂ := blockDiagonal' (fun j => (W j).N)
  let o (j : J) : ι := ⟨j,(W j).o⟩
  let g (j : J) : ι := ⟨j,(W j).j⟩
  obtain ⟨hm⟩ := Graded.sums H.tensor (fun j => (W j).ι) (fun j => (W j).w) (fun j => (W j).N) (fun j => (W j).place)
  refine ⟨⟨ι,N,w,o,g,?_,?_,fun j => (W j).start, fun j => (W j).finish,?_,?_,hm⟩⟩
  · constructor
    · rintro ⟨j,u⟩
      exact (blockDiagonal'_apply_eq _ _ _ _).trans ((W j).shape.diag u)
    rintro ⟨j,u⟩ ⟨k,v⟩ h hle
    by_cases e : j = k
    · subst k
      exact (blockDiagonal'_apply_eq _ _ _ _).trans
        ((W j).shape.zero u v (fun hv => h (by rw [hv])) hle)
    exact blockDiagonal'_apply_ne _ _ _ e
  · rintro ⟨j,u⟩ ⟨k,v⟩ hlo hhi
    by_cases e : j = k
    · subst k
      rw [show N ⟨j,u⟩ ⟨j,v⟩ = (W j).N u v from blockDiagonal'_apply_eq _ _ _ _]
      exact (W j).below u v hlo hhi
    rw [show N ⟨j,u⟩ ⟨k,v⟩ = 0 from blockDiagonal'_apply_ne _ _ _ e]
    exact zero_mem _
  · intro j
    exact (blockDiagonal'_apply_eq _ _ _ _).trans (W j).value
  rintro j ⟨k,v⟩
  by_cases e : j = k
  · subst k
    rw [show N (o j) ⟨j,v⟩ = (W j).N (W j).o v from blockDiagonal'_apply_eq _ _ _ _]
    exact (W j).inside _
  rw [show N (o j) ⟨k,v⟩ = 0 from blockDiagonal'_apply_ne _ _ _ e]
  exact zero_mem _
end Geometry
end NumericalBridge
#print axioms NumericalBridge.Geometry.join
