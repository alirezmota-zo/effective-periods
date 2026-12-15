import NamedFrames

/-! # The numerical conclusion from a geometric realization

Neither countable descent nor the geometricity of the three-dimensional
quotient is an additional input. Membership of the full path is required.
-/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion Frame FrameTower Projectors OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 320000

variable {L : ℕ → Cell} {C : Chain L} {p : RSys.Pred qbar HT}

structure Source (C : Chain L) (p : RSys.Pred qbar HT) where
  cover : CellCover C
  tensor : p.TensorClosed
  geometric : ∀ n, p (L (C.a n)).X
  comparison : ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (X : RSys qbar HT ι), p X → X.Generic
  log : ∀ x : ℂ, IsAlgebraic ℚ (Complex.exp x) → p (TMatrix.step 0 x).toSys
  path : ∀ n : ℕ, p (Depth.Ordinary.adapted (n+1)).toSys
  visible : ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar HT ι)
    (h : p X) (w : ι → ℕ),
    (∀ t : ℂˣ, (X.T (t,1)).val * (X.P⁻¹).val =
      (X.P⁻¹).val * diagonal (fun j => (t:ℂ)^w j)) →
    ∃ l : C.seq.tower.Place (frameOf X (comparison X h)),
      ∀ t : ℂˣ, let Z := L (C.a l.n);
        let E : Matrix Z.ι ι ℂ := column (S := frameOf X (comparison X h)) (L := Z.sys) l.e;
        (Z.X.T (t,1)).val * E = E * (X.T (t,1)).val
  segment : ∀ n x, x ∈ segmentsAt (n+1) → Row C.seq true n x
  sums : ∀ {J : Type} [Fintype J] [DecidableEq J] (ι : J → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (w : ∀ j, ι j → ℕ)
    (N : ∀ j, Matrix (ι j) (ι j) ℂ),
    (∀ j, Marked C.seq (w j) (MixedOrbit.D (w j) * N j)) →
    Marked C.seq (fun i : Σ j, ι j => w i.1 i.2)
      (MixedOrbit.D (fun i : Σ j, ι j => w i.1 i.2) * blockDiagonal' N)

namespace Source
variable (D : Source C p)

def family : FrameFamily p where
  closed := D.tensor
  comparison := D.comparison
  bound := by
    intro S hs
    rw [show AlgebraKZ = P from exact_ring]
    intro x hx
    obtain ⟨n,u,v,he⟩ := D.cover.exhaust ⟨x,hx⟩
    change (((L (C.a n)).X.P⁻¹).val u v) = x at he
    rw [← he]
    exact hs _ (D.geometric n) (fun l => D.cover.effective n l.1 l.2) u v

def columnModel {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} {B : Matrix ι ι ℂ}
    (b : Graded p w B) : ColumnModel C w B := by
  let g := D.comparison b.X b.mem
  have h (t : ℂˣ) : (b.X.T (t,1)).val * (b.X.P⁻¹).val =
      (b.X.P⁻¹).val * diagonal (fun j => (t:ℂ)^w j) := by
    rw [b.comparison,b.action]
  let e := D.visible b.X b.mem w h
  let l := e.choose
  refine ⟨b.X,g,b.comparison,l,?_⟩
  intro t
  let Z := L (C.a l.n)
  let E : Matrix Z.ι ι ℂ := column (S := frameOf b.X g) (L := Z.sys) l.e
  have hv : Z.sys.B * E = E * (b.X.P⁻¹).val := l.ok.comm
  have ht : (Z.X.T (t,1)).val * E = E * (b.X.T (t,1)).val := e.choose_spec t
  change (Z.X.T (t,1)).val * (Z.sys.B * E) =
    (Z.sys.B * E) * diagonal (fun j => (t:ℂ)^w j)
  rw [hv,← Matrix.mul_assoc,ht,Matrix.mul_assoc,h,Matrix.mul_assoc]

def observations : Paths C.seq where
  logs x hx := (D.columnModel (Graded.log_frame D.tensor x (D.log _ hx))).mark
  associator n := (D.columnModel (Graded.signed D.tensor (D.path n))).mark
  segment := D.segment
  sums := D.sums

def linked : ColumnModel C w zetaB :=
  D.columnModel (Graded.linked D.family (D.path 7))

include D in
theorem assemble : HasNumericalComparisons :=
  D.cover.finite_comparisons D.observations D.linked
end Source

def HasArithmeticSource : Prop :=
  ∃ (L : ℕ → Cell) (C : Chain L) (p : RSys.Pred qbar HT), Nonempty (Source C p)

theorem target_of_source : HasArithmeticSource → Target := by
  rintro ⟨_,_,_,⟨D⟩⟩
  exact target_of_finite_comparisons D.assemble

end NumericalBridge
#check NumericalBridge.target_of_source
#print axioms NumericalBridge.Source.assemble
#print axioms NumericalBridge.target_of_source
