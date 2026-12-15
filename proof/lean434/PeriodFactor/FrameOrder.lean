import PeriodFactor.HarmonicFrame
import PeriodFactor.MixedRows
import Mathlib.Data.Sum.Order

/-!
# Extending an order on the seed of a generating frame

The chosen higher Lyndon words and the chosen segments already satisfy
independence modulo their respective lower algebras. The three successive
blocks of natural-number stages allow arbitrarily many weights in each.
-/
noncomputable section
namespace PeriodFactor.Numbers.GeneratingFrame
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

abbrev Stage := ℕ ⊕ₗ (ℕ ⊕ₗ ℕ)
instance : WellFoundedLT Stage :=
  Sum.lex_wf Nat.lt_wfRel.wf (Sum.lex_wf Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

namespace Stage
abbrev seed (n : ℕ) : Stage := Sum.inlₗ n
abbrev higher (n : ℕ) : Stage := Sum.inrₗ (Sum.inlₗ n)
abbrev extra (n : ℕ) : Stage := Sum.inrₗ (Sum.inrₗ n)

@[elab_as_elim] theorem cases {p : Stage → Prop} (s : Stage)
    (hs : ∀ n, p (seed n)) (hh : ∀ n, p (higher n)) (he : ∀ n, p (extra n)) : p s := by
  obtain ⟨n|r,rfl⟩ := toLex.surjective s
  · exact hs n
  obtain ⟨n|n,rfl⟩ := toLex.surjective r
  · exact hh n
  · exact he n
end Stage

abbrev seed (G : GeneratingFrame) : Set ℂ := G.L ∪ coreWords

/-- Only the seed requires new independence data. -/
structure SeedOrder (G : GeneratingFrame) where
  u : ↥G.seed → ℕ
  S0 : ℕ → Subalgebra k ℂ
  mono0 : Monotone S0
  bound : ∀ n, S0 n ≤ Algebra.adjoin k (insert (tau : ℂ) G.seed)
  earlier0 : ∀ j t, u j < t → j.val ∈ S0 t
  indep0 : ∀ n, LinearIndependent k (fun j : {j // u j = n} =>
    (S0 n).toSubmodule.mkQ j.val.val)

def seedIndex (G : GeneratingFrame) (x : ↥G.seed) : ↥(G.R ∪ G.T) :=
  ⟨x,Or.inl (Or.inl x.property)⟩

def higherIndex (G : GeneratingFrame) (n : ℕ) (x : ↥(G.higher.B n)) : ↥(G.R ∪ G.T) :=
  ⟨x,Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨n,x.property⟩))⟩

def extraIndex (G : GeneratingFrame) (n : ℕ) (x : ↥(G.extra.B n)) : ↥(G.R ∪ G.T) :=
  ⟨x,Or.inr (Set.mem_iUnion.mpr ⟨n,x.property⟩)⟩

namespace SeedOrder
variable {G : GeneratingFrame} (D : SeedOrder G)

/-- Explicit lower algebra in each block. -/
def S (s : Stage) : Subalgebra k ℂ :=
  Sum.elim D.S0 (fun t => Sum.elim
    (lowerWeights (insert (tau : ℂ) G.seed) laterWords)
    (lowerWeights (zetaLog : Set ℂ) segmentsAt) (ofLex t)) (ofLex s)

/-- Actual complex values assigned to this stage. -/
def part (s : Stage) : Set ℂ :=
  Sum.elim (fun n => Set.range (fun j : {j // D.u j = n} => j.val.val))
    (fun t => Sum.elim G.higher.B G.extra.B (ofLex t)) (ofLex s)

theorem part_indep (s : Stage) : LinearIndepOn k (D.S s).toSubmodule.mkQ (D.part s) := by
  induction s using Stage.cases with
  | hs n =>
    change LinearIndepOn k (D.S0 n).toSubmodule.mkQ
      (Set.range (fun j : {j // D.u j = n} => j.val.val))
    refine (linearIndepOn_range_iff ?_ _).mpr (D.indep0 n)
    exact fun _ _ e => Subtype.ext (Subtype.ext e)
  | hh n => exact G.higher.indep n
  | he n => exact G.extra.indep n

private theorem lower_step {E : Set ℂ} {r : ℕ → Set ℂ} (T : Selection E r)
    {m n : ℕ} (h : m < n) :
    lowerWeights E r m ≤ lowerWeights E r n ∧ T.B m ⊆ lowerWeights E r n := by
  constructor
  · apply Algebra.adjoin_mono
    apply Set.union_subset_union_right
    exact Set.iUnion₂_mono' fun t ht => ⟨t,ht.trans h,Set.Subset.rfl⟩
  · exact fun _ hx => Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.mpr
      ⟨m,Set.mem_iUnion.mpr ⟨h,T.sub m hx⟩⟩))

private theorem base_lower (E : Set ℂ) (r : ℕ → Set ℂ) (n : ℕ) :
    Algebra.adjoin k E ≤ lowerWeights E r n :=
  Algebra.adjoin_mono Set.subset_union_left

private theorem seed_sub (G : GeneratingFrame) :
    insert (tau : ℂ) G.seed ⊆ zetaLog :=
  Set.insert_subset (Algebra.subset_adjoin (s := zetaLogValues) (Or.inl rfl))
    (fun _ hx => G.R_sub (Or.inl hx))

private theorem high_le (G : GeneratingFrame) (n : ℕ) :
    lowerWeights (insert (tau : ℂ) G.seed) laterWords n ≤ zetaLog := by
  refine Algebra.adjoin_le (Set.union_subset (seed_sub G) ?_)
  apply Set.iUnion₂_subset
  intro m _
  exact G.higher.generate zetaLog (seed_sub G)
    (fun t _ hx => G.R_sub (Or.inr (Set.mem_iUnion.mpr ⟨t,hx⟩))) m

private theorem zeta_le (n : ℕ) : zetaLog ≤ lowerWeights (zetaLog : Set ℂ) segmentsAt n :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

private theorem part_step {s t : Stage} (h : s < t) :
    D.S s ≤ D.S t ∧ D.part s ⊆ D.S t := by
  induction s using Stage.cases <;> induction t using Stage.cases
  · rename_i m n
    have hm : m < n := Sum.Lex.inl_lt_inl_iff.mp h
    refine ⟨D.mono0 hm.le,?_⟩
    rintro _ ⟨j,rfl⟩
    exact D.earlier0 j n (j.property.trans_lt hm)
  · rename_i m n
    refine ⟨(D.bound m).trans (base_lower _ _ n),?_⟩
    rintro _ ⟨j,rfl⟩
    exact Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _ j.val.property))
  · rename_i m n
    refine ⟨(D.bound m).trans ((Algebra.adjoin_le (seed_sub G)).trans (zeta_le n)),?_⟩
    rintro _ ⟨j,rfl⟩
    exact zeta_le n (G.R_sub (Or.inl j.val.property))
  · exact (Sum.Lex.not_inr_lt_inl h).elim
  · exact lower_step G.higher (Sum.Lex.inl_lt_inl_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h))
  · rename_i m n
    exact ⟨(high_le G m).trans (zeta_le n),
      fun _ hx => zeta_le n (G.R_sub (Or.inr (Set.mem_iUnion.mpr ⟨m,hx⟩)))⟩
  · exact (Sum.Lex.not_inr_lt_inl h).elim
  · exact (Sum.Lex.not_inr_lt_inl (Sum.Lex.inr_lt_inr_iff.mp h)).elim
  · exact lower_step G.extra (Sum.Lex.inr_lt_inr_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h))

theorem mono : Monotone D.S := by
  intro s t h
  rcases h.eq_or_lt with e | e
  · exact e ▸ le_rfl
  · exact (D.part_step e).1

private theorem belongs (j : ↥(G.R ∪ G.T)) : ∃ s, (j : ℂ) ∈ D.part s := by
  rcases j.property with ((hj | hj) | hj)
  · exact ⟨Stage.seed (D.u ⟨j,hj⟩),⟨⟨⟨j,hj⟩,rfl⟩,rfl⟩⟩
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hj
    exact ⟨Stage.higher n,hn⟩
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hj
    exact ⟨Stage.extra n,hn⟩

/-- Each member belongs to exactly one stage, by independence and earlier inclusion. -/
def w (j : ↥(G.R ∪ G.T)) : Stage := (D.belongs j).choose

theorem w_eq_iff (j : ↥(G.R ∪ G.T)) (s : Stage) : D.w j = s ↔ (j : ℂ) ∈ D.part s := by
  have hw : (j : ℂ) ∈ D.part (D.w j) := (D.belongs j).choose_spec
  refine ⟨fun e => e ▸ hw,fun hs => ?_⟩
  rcases lt_trichotomy (D.w j) s with h | h | h
  · exact ((D.part_indep s).ne_zero hs
      ((Submodule.Quotient.mk_eq_zero _).mpr ((D.part_step h).2 hw))).elim
  · exact h
  · exact ((D.part_indep _).ne_zero hw
      ((Submodule.Quotient.mk_eq_zero _).mpr ((D.part_step h).2 hs))).elim

theorem earlier : ∀ j s, D.w j < s → (G.y j : ℂ) ∈ D.S s :=
  fun j _ h => (D.part_step h).2 (D.belongs j).choose_spec

theorem indep (s : Stage) : LinearIndependent k (fun j : {j // D.w j = s} =>
    (D.S s).toSubmodule.mkQ (G.y j : ℂ)) := by
  let f : {j // D.w j = s} → ↥(D.part s) :=
    fun j => ⟨j.val.val,(D.w_eq_iff j.val s).mp j.property⟩
  have hf : Function.Injective f :=
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : ↥(D.part s) => x.val) e))
  exact (D.part_indep s).linearIndependent.comp f hf

def ordered {A : Window.Atlas} (slots : ∀ j, Window.Slot A G.y (D.S (D.w j)) j) :
    Window.Ordered A G.y Stage :=
  ⟨D.w,D.S,D.mono,D.earlier,D.indep,slots⟩

@[simp] theorem w_seed (x : ↥G.seed) :
    D.w (G.seedIndex x) = Stage.seed (D.u x) :=
  (D.w_eq_iff _ _).mpr ⟨⟨x,rfl⟩,rfl⟩

@[simp] theorem w_higher (n : ℕ) (x : ↥(G.higher.B n)) :
    D.w (G.higherIndex n x) = Stage.higher n :=
  (D.w_eq_iff _ _).mpr x.property

@[simp] theorem w_extra (n : ℕ) (x : ↥(G.extra.B n)) :
    D.w (G.extraIndex n x) = Stage.extra n :=
  (D.w_eq_iff _ _).mpr x.property

/-- Supply the three sorts of slots directly at their explicit lower algebras. -/
def orderedByStage {A : Window.Atlas}
    (first : ∀ x : ↥G.seed, Window.Slot A G.y (D.S0 (D.u x)) (G.seedIndex x))
    (later : ∀ n (x : ↥(G.higher.B n)), Window.Slot A G.y
      (lowerWeights (insert (tau : ℂ) G.seed) laterWords n) (G.higherIndex n x))
    (last : ∀ n (x : ↥(G.extra.B n)), Window.Slot A G.y
      (lowerWeights (zetaLog : Set ℂ) segmentsAt n) (G.extraIndex n x)) :
    Window.Ordered A G.y Stage := by
  refine D.ordered (fun j => Classical.choice ?_)
  rcases j.property with ((hj | hj) | hj)
  · let x : ↥G.seed := ⟨j,hj⟩
    change Nonempty (Window.Slot A G.y (D.S (D.w (G.seedIndex x))) _)
    rw [D.w_seed]
    exact ⟨first x⟩
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hj
    let x : ↥(G.higher.B n) := ⟨j,hn⟩
    change Nonempty (Window.Slot A G.y (D.S (D.w (G.higherIndex n x))) _)
    rw [D.w_higher]
    exact ⟨later n x⟩
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hj
    let x : ↥(G.extra.B n) := ⟨j,hn⟩
    change Nonempty (Window.Slot A G.y (D.S (D.w (G.extraIndex n x))) _)
    rw [D.w_extra]
    exact ⟨last n x⟩

end SeedOrder
end PeriodFactor.Numbers.GeneratingFrame
