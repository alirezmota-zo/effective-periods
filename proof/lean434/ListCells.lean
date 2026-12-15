import CellCover

/-! # Nested effective sums of a countable list of comparison systems -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers Frame FrameTower Projectors
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.Exponential
open NumberField Matrix
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 320000

structure ListCells (p : RSys.Pred qbar HT) (B : ℕ → Cell) where
  tensor : p.TensorClosed
  comparison : ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (X : HSys ι), p X → X.ArchComparison
  mem : ∀ n, p (B n).X
  effective : ∀ n, (B n).sys.Effective
  exhaust : ∀ x : P, ∃ n, ∃ i j : (B n).ι, (B n).sys.B i j = P.val x
  types : ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ t : CMType K, ∃ j, CMGeometry.Models (B j).X t

structure Listed (p : RSys.Pred qbar HT) (B : ℕ → Cell) where
  L : ℕ → Cell
  C : Chain L
  cover : CellCover C
  geometric : ∀ n, p (L (C.a n)).X
  even : ∀ n, C.a n = 2*n
  odd : ∀ n, L (2*n+1) = B n

structure CellMap (a b : Cell) where
  e : a.ι ↪ b.ι
  ok : a.sys.Includes b.sys e
  aligns : Matches a b e

namespace CellMap
variable {a b c : Cell}

def refl (a : Cell) : CellMap a a where
  e := Function.Embedding.refl _
  ok := ⟨fun _ _ => rfl,fun i h => (h ⟨i,rfl⟩).elim⟩
  aligns := by
    intro t
    have h : column (S := a.sys) (L := a.sys) (Function.Embedding.refl _) = 1 := by
      ext i j
      simp [column,Matrix.one_apply]
    rw [h,Matrix.mul_one,Matrix.one_mul]

theorem columns {S L R : Frame} (u : S.ι ↪ L.ι) (v : L.ι ↪ R.ι) :
    column (S := S) (L := R) (u.trans v) =
      column (S := L) (L := R) v * column (S := S) (L := L) u := by
  ext i j
  simp [Matrix.mul_apply,column]

def trans (u : CellMap a b) (v : CellMap b c) : CellMap a c where
  e := u.e.trans v.e
  ok := by
    constructor
    · exact fun i j => (v.ok.inside _ _).trans (u.ok.inside i j)
    intro i hi j
    by_cases hv : i ∈ Set.range v.e
    · obtain ⟨k,rfl⟩ := hv
      have hu : k ∉ Set.range u.e := by
        rintro ⟨l,rfl⟩
        exact hi ⟨l,rfl⟩
      exact (v.ok.inside _ _).trans (u.ok.outside k hu j)
    exact v.ok.outside i hv _
  aligns := by
    intro t
    rw [columns (S := a.sys) (L := b.sys) (R := c.sys),← Matrix.mul_assoc,
      v.aligns t,Matrix.mul_assoc,u.aligns t,Matrix.mul_assoc]
end CellMap

namespace ListCells
variable {p : RSys.Pred qbar HT} {B : ℕ → Cell} (D : ListCells p B)

private theorem sum_effective (a b : Cell) (i : ℤ × ℤ)
    (hi : (a.X.sum b.X).hodgePiece id i ≠ ⊥) : 0 ≤ i.1 := by
  by_contra hn
  have h₁ : a.X.hodgePiece id i = ⊥ :=
    Classical.byContradiction fun h => hn (a.stage.effective i h)
  have h₂ : b.X.hodgePiece id i = ⊥ :=
    Classical.byContradiction fun h => hn (b.stage.effective i h)
  apply hi
  apply eq_bot_iff.mpr
  intro x hx
  let l := x ∘ Sum.inl
  let r := x ∘ Sum.inr
  have e : Sum.elim l r = x := by funext j; cases j <;> rfl
  have h (t : HT) :
      Sum.elim ((a.X.T t).val *ᵥ l) ((b.X.T t).val *ᵥ r) = hodgeChar i t • x := by
    rw [← fromBlocks_mulVec_sumElim_diag,e]
    exact RSys.mem_hodgePiece.mp hx t
  have hl : l ∈ a.X.hodgePiece id i :=
    RSys.mem_hodgePiece.mpr fun t => funext fun j => congrFun (h t) (.inl j)
  have hr : r ∈ b.X.hodgePiece id i :=
    RSys.mem_hodgePiece.mpr fun t => funext fun j => congrFun (h t) (.inr j)
  rw [h₁,Submodule.mem_bot] at hl
  rw [h₂,Submodule.mem_bot] at hr
  rw [Submodule.mem_bot,← e,hl,hr]
  funext j
  cases j <;> rfl

private abbrev Piece (p : RSys.Pred qbar HT) :=
  {a : Cell // p a.X ∧ a.sys.Effective}

private def single (n : ℕ) : Piece p := ⟨B n,D.mem n,D.effective n⟩

private def append (a b : Piece p) : Piece p := by
  have hp := D.tensor.sum a.property.1 b.property.1
  refine ⟨⟨a.val.ι ⊕ b.val.ι,a.val.X.sum b.val.X,
    Arch.Stage.of_comparison D.tensor D.comparison hp (sum_effective a.val b.val)⟩,hp,?_⟩
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact a.property.2 i j
    | inr j => exact P.zero_mem
  | inr i =>
    cases j with
    | inl j => exact P.zero_mem
    | inr j => exact b.property.2 i j

private def make {a b : Cell} (e : a.ι ↪ b.ι) (h : a.sys.Includes b.sys e)
    (hi : ∀ (t : ℂˣ) i j, (b.X.T (t,1)).val (e i) (e j) = (a.X.T (t,1)).val i j)
    (ho : ∀ (t : ℂˣ) i, i ∉ Set.range e → ∀ j, (b.X.T (t,1)).val i (e j) = 0) :
    CellMap a b where
  e := e
  ok := h
  aligns := by
    intro t
    ext i j
    rw [read_column (S := a.sys) (L := b.sys) (e := e)]
    by_cases he : i ∈ Set.range e
    · obtain ⟨l,rfl⟩ := he
      rw [read_inside (S := a.sys) (L := b.sys) (e := e),hi]
    rw [read_outside (S := a.sys) (L := b.sys) (e := e) _ _ he,ho _ _ he]

private def left (a b : Piece p) : CellMap a.val (D.append a b).val := by
  let e : a.val.ι ↪ a.val.ι ⊕ b.val.ι := ⟨Sum.inl,Sum.inl_injective⟩
  refine make e ⟨fun _ _ => rfl,?_⟩ (fun _ _ _ => rfl) ?_
  · rintro (i|i) hi j
    · exact (hi ⟨i,rfl⟩).elim
    rfl
  · rintro _ (i|i) hi j
    · exact (hi ⟨i,rfl⟩).elim
    rfl

private def right (a b : Piece p) : CellMap b.val (D.append a b).val := by
  let e : b.val.ι ↪ a.val.ι ⊕ b.val.ι := ⟨Sum.inr,Sum.inr_injective⟩
  refine make e ⟨fun _ _ => rfl,?_⟩ (fun _ _ _ => rfl) ?_
  · rintro (i|i) hi j
    · rfl
    exact (hi ⟨i,rfl⟩).elim
  · rintro _ (i|i) hi j
    · rfl
    exact (hi ⟨i,rfl⟩).elim

private def partialSum : ℕ → Piece p
  | 0 => D.single 0
  | n+1 => D.append (partialSum n) (D.single (n+1))

private def S (n : ℕ) := (D.partialSum n).val

private def last : ∀ n, CellMap (B n) (D.S n)
  | 0 => CellMap.refl _
  | n+1 => D.right (D.partialSum n) (D.single (n+1))

private def nextMap (n : ℕ) : CellMap (D.S n) (D.S (n+1)) :=
  D.left (D.partialSum n) (D.single (n+1))

end ListCells
namespace CellMap

variable {S : ℕ → Cell} (f : ∀ n, CellMap (S n) (S (n+1)))

def iterate {n m} (h : n ≤ m) : CellMap (S n) (S m) :=
  Nat.leRec (motive := fun m _ => CellMap (S n) (S m)) (refl _)
    (fun k _ u => u.trans (f k)) h

theorem iterate_self (n i) : (iterate f (le_refl n)).e i = i := by
  rw [iterate,Nat.leRec_self]
  rfl

theorem iterate_comp {n m l} (h : n ≤ m) (t : m ≤ l) (i) :
    (iterate f (h.trans t)).e i = (iterate f t).e ((iterate f h).e i) := by
  induction t with
  | refl => rw [iterate_self]
  | step t ih =>
    unfold iterate at ih ⊢
    rw [Nat.leRec_succ _ _ (h.trans t),Nat.leRec_succ _ _ t]
    exact congrArg ((f _).e) ih

end CellMap
namespace ListCells
variable {p : RSys.Pred qbar HT} {B : ℕ → Cell} (D : ListCells p B)

/-- Even indices give the running direct sums. Odd indices retain the
original systems in their original bases. -/
private def weave (n : ℕ) : Cell :=
  if n % 2 = 0 then D.S (n/2) else B (n/2)

private theorem weave_even (n : ℕ) : D.weave (2*n) = D.S n := by
  rw [weave,if_pos (by omega),show 2*n/2 = n by omega]

private theorem weave_odd (n : ℕ) : D.weave (2*n+1) = B n := by
  rw [weave,if_neg (by omega),show (2*n+1)/2 = n by omega]

private def arrows (n : ℕ) : CellMap (D.weave (2*n)) (D.weave (2*(n+1))) := by
  rw [D.weave_even,D.weave_even]
  exact D.nextMap n

private def chain : Chain D.weave where
  a := fun n => 2*n
  emb h := (CellMap.iterate (S := fun n => D.weave (2*n)) D.arrows h).e
  ok h := (CellMap.iterate (S := fun n => D.weave (2*n)) D.arrows h).ok
  ident := CellMap.iterate_self (S := fun n => D.weave (2*n)) D.arrows
  comp h t := CellMap.iterate_comp (S := fun n => D.weave (2*n)) D.arrows h t
  compatible h := (CellMap.iterate (S := fun n => D.weave (2*n)) D.arrows h).aligns

private def insertAt (j : ℕ) : CellMap (D.weave j) (D.weave (2*(j/2))) := by
  rw [D.weave_even]
  by_cases h : j%2 = 0
  · rw [weave,if_pos h]
    exact CellMap.refl _
  rw [weave,if_neg h]
  exact D.last _

private def placement (j : ℕ) : D.chain.seq.tower.Place (D.weave j).sys :=
  ⟨j/2,(D.insertAt j).e,(D.insertAt j).ok⟩

private def cover : CellCover D.chain where
  effective n := by
    change (D.weave (2*n)).sys.Effective
    rw [D.weave_even]
    exact (D.partialSum n).property.2
  exhaust x := by
    obtain ⟨n,i,j,he⟩ := D.exhaust x
    refine ⟨n,?_⟩
    change ∃ i j : (D.weave (2*n)).ι, (D.weave (2*n)).sys.B i j = P.val x
    rw [D.weave_even]
    exact ⟨_,_,((D.last n).ok.inside i j).trans he⟩
  place := D.placement
  aligns j := (D.insertAt j).aligns
  types := by
    intro K _ _ t
    obtain ⟨n,h⟩ := D.types K t
    refine ⟨2*n+1,?_⟩
    rw [D.weave_odd]
    exact h

def realize : Listed p B where
  L := D.weave
  C := D.chain
  cover := D.cover
  geometric n := by
    change p (D.weave (2*n)).X
    rw [D.weave_even]
    exact (D.partialSum n).property.1
  even _ := rfl
  odd := D.weave_odd

end ListCells

namespace Listed
variable {p : RSys.Pred qbar HT} {B : ℕ → Cell} (R : Listed p B)

private def original (n : ℕ) :
    {l : R.C.seq.tower.Place (B n).sys //
      Matches (B n) (R.L (R.C.a l.n)) l.e} := by
  rw [← R.odd n]
  exact ⟨R.cover.place _,R.cover.aligns _⟩

def loc (n : ℕ) : R.C.seq.tower.Place (B n).sys := (R.original n).val

theorem align (n : ℕ) :
    Matches (B n) (R.L (R.C.a (R.loc n).n)) (R.loc n).e := (R.original n).property

end Listed
#print axioms ListCells.realize
#print axioms Listed.align
end NumericalBridge
