import NumericalHodge
import PathInventory

/-! # Assembly from ordinary archimedean systems and their marked subspaces -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers Frame FrameTower Projectors OddReflection
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.Exponential
open NumberField Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

def Matches (b c : Cell) (e : b.ι ↪ c.ι) : Prop :=
  ∀ t : ℂˣ, (c.X.T (t,1)).val * column (S := b.sys) (L := c.sys) e =
    column (S := b.sys) (L := c.sys) e * (b.X.T (t,1)).val

structure Chain (L : ℕ → Cell) where
  a : ℕ → ℕ
  emb : ∀ {n m : ℕ}, n ≤ m → (L (a n)).ι ↪ (L (a m)).ι
  ok : ∀ {n m : ℕ} (h : n ≤ m), (L (a n)).sys.Includes (L (a m)).sys (emb h)
  ident : ∀ n i, emb (le_refl n) i = i
  comp : ∀ {n m l : ℕ} (h : n ≤ m) (t : m ≤ l) i, emb (h.trans t) i = emb t (emb h i)
  compatible : ∀ {n m : ℕ} (h : n ≤ m), Matches (L (a n)) (L (a m)) (emb h)

variable {L : ℕ → Cell}
def Chain.seq (C : Chain L) : Subsequence (data L) where
  a := C.a
  emb := C.emb
  ok := C.ok
  ident := C.ident
  comp := C.comp
  compat := fun {_ m} h => (L (C.a m)).follow (C.ok h).comm (C.compatible h)

structure CellCover (C : Chain L) where
  effective : ∀ n, (L (C.a n)).sys.Effective
  exhaust : ∀ x : P, ∃ n, ∃ u v : (L (C.a n)).ι, (L (C.a n)).sys.B u v = P.val x
  place : ∀ j, C.seq.tower.Place (L j).sys
  aligns : ∀ j, Matches (L j) (L (C.a (place j).n)) (place j).e
  types : ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ p : CMType K, ∃ j, CMGeometry.Models (L j).X p

variable {C : Chain L}
def CellCover.inv (K : CellCover C) : Inventory (data L) C.seq where
  chart := chart L
  loc := K.place
  align n := (L (C.a (K.place n).n)).follow (K.place n).ok.comm (K.aligns n)
  eff := K.effective
  hit := K.exhaust

/-- A numerical matrix with a designated column grading on its Betti image. -/
structure ColumnModel (C : Chain L) {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (B : Matrix ι ι ℂ) where
  X : RSys qbar HT ι
  gen : X.Generic
  comparison : (X.P⁻¹).val = B
  loc : C.seq.tower.Place (frameOf X gen)
  eigen : ∀ t : ℂˣ, let Z := L (C.a loc.n);
                    let E : Matrix Z.ι ι ℂ := column (S := frameOf X gen) (L := Z.sys) loc.e;
                    (Z.X.T (t,1)).val * (Z.sys.B * E) =
                      (Z.sys.B * E) * diagonal fun j => (t:ℂ)^w j

def ColumnModel.mark {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ}
    {B : Matrix ι ι ℂ} (M : ColumnModel C w B) : Marked C.seq w B where
  X := M.X
  gen := M.gen
  comparison := M.comparison
  loc := M.loc
  weights := (L (C.a M.loc.n)).pin w M.eigen

def CellCover.comparisons (K : CellCover C) (H : Paths C.seq) (Z : ColumnModel C w zetaB)
    (R : Solution (data L)) : NumericalComparisons (K.inv.system R).blocks where
  dir := C.seq.tower.dir
  label := C.seq.tower.label
  section_dir _ := rfl
  base := C.seq.tower.base
  geometry := (K.inv.system R).geometry
  cm := K.inv.cm R K.types
  mixed := H.mixed R K.inv
  logarithm := (H.two.install R).observe _
  linked := (Z.mark.install R).observe _

theorem CellCover.finite_comparisons (K : CellCover C) (H : Paths C.seq)
    (Z : ColumnModel C w zetaB) : HasNumericalComparisons := by
  obtain ⟨R⟩ := (data L).solve
  exact ⟨_,_,⟨K.comparisons H Z R⟩⟩

theorem CellCover.target (K : CellCover C) (H : Paths C.seq) (Z : ColumnModel C w zetaB) :
    Target := target_of_finite_comparisons (K.finite_comparisons H Z)
end NumericalBridge
#print axioms NumericalBridge.CellCover.target
