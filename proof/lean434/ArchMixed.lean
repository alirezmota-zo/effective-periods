import ArchLayers
import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchDefs

noncomputable section
namespace PeriodFactor.Numbers.Arch
open Matrix OAI.NumberTheory.Transcendence.Groups
open scoped ComplexOrder

variable {n : Type} [DecidableEq n] [Fintype n] {K : IntermediateField ℚ ℂ}
  {X : RSys K HT n}

/-- The weightwise property in the upstream definition of mixed systems. -/
def polar (K : IntermediateField ℚ ℂ) (w : ℤ) : RSys.Pred K HT :=
  fun _ _ _ Y => Y.Polarizable weilParam ((archTate K).linePow (-w))

lemma of_mixed (hx : X.Mixed id (polar K)) : PolarQuotients X := by
  intro a Y w hs hw
  cases isEmpty_or_nonempty a with
  | inr h =>
    letI := h
    exact hx.prop hs hw
  | inl h =>
    letI := h
    refine ⟨1,⟨⟨fun _ _ => Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩,?_⟩⟩
    rw [Subsingleton.elim (1 * (Y.T weilParam).val) 1]
    exact Matrix.PosDef.one

lemma mixed_iff :
    X.Mixed id (polar K) ↔ X.GoodWeights id ∧ PolarQuotients X := by
  refine ⟨fun hx => ⟨hx.toGoodWeights,of_mixed hx⟩,?_⟩
  rintro ⟨hx,h⟩
  exact ⟨hx,fun {_ a} _ _ _ {Y} hs hw => h (.of a) Y _ hs hw⟩

/-- The archimedean comparison assertion on a tensor-closed family
automatically applies to the pure graded quotients constructed above. -/
lemma of_family {p : RSys.Pred K HT} (hc : p.TensorClosed)
    (comp : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] (Y : RSys K HT a),
      p Y → Y.ArchComparison) (hx : p X) : PolarQuotients X :=
  fun _ Y _ hs hw => (comp Y (hc.subquotient hx hs)).polarizable hw

def familyBlock {p : RSys.Pred K HT} (hc : p.TensorClosed)
    (comp : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] (Y : RSys K HT a),
      p Y → Y.ArchComparison) (hx : p X) : BlockPolar X.group :=
  block X (comp X hx).weights (of_family hc comp hx) (X.mt_le_group id)

/-- The lower Hodge filtration bound is equivalent to nonnegativity of
the first index of every nonzero bidegree. -/
lemma effective_iff (hx : X.IsMHS id) :
    X.F id 0 = ⊤ ↔ ∀ i, X.hodgePiece id i ≠ ⊥ → 0 ≤ i.1 := by
  constructor
  · intro h i hi
    let f : Module.End ℂ (n → ℂ) := (X.T param).val.mulVecLin
    let E := fun j : ℤ => f.eigenspace ((2:ℂ)^j)
    have hind : iSupIndep E :=
      f.eigenspaces_iSupIndep.comp (zpow_right_strictMono₀ (one_lt_two : (1:ℂ) < 2)).injective
    have hv (j) : X.hodgePiece id j ≤ E j.1 := by
      intro v hv
      unfold E
      rw [Module.End.mem_eigenspace_iff]
      simpa only [id_eq, param, hodgeChar_apply, Units.val_one, _root_.one_zpow, mul_one] using!
        RSys.mem_hodgePiece.mp hv param
    by_contra hn
    apply hi
    apply eq_bot_iff.mpr
    refine hind i.1 (hv i) ?_
    refine le_top.trans (h.ge.trans (iSup₂_le fun j hj => ?_))
    exact le_iSup₂_of_le j.1 (show j.1 ≠ i.1 by omega) (hv j)
  · intro h
    obtain ⟨M,hm⟩ := hx
    refine top_unique (M.iSup_piece.ge.trans (iSup_le fun i => ?_))
    have hi : M.piece i ≤ X.hodgePiece id i := by
      intro x hx
      apply RSys.mem_hodgePiece.mpr
      intro t
      rw [hm.act]
      exact mem_hodgeSpace.mp (M.action_spec i hx) t
    by_cases hz : X.hodgePiece id i = ⊥
    · exact hi.trans (hz.trans_le bot_le)
    exact le_iSup₂_of_le i (h i hz) hi

open OAI.NumberTheory.Transcendence (qbar)

/-- A comparison system ready for the finite orbit argument. -/
structure Stage (X : HSys n) : Prop where
  effective : ∀ i, X.hodgePiece id i ≠ ⊥ → 0 ≤ i.1
  weights : X.GoodWeights id
  polar : PolarQuotients X
  group_eq : X.group = X.mt id
  generic : X.Generic

namespace Stage
variable {Y : HSys n}

lemma mhs (h : Stage Y) : Y.IsMHS id := h.weights.mhs

lemma F_zero (h : Stage Y) : Y.F id 0 = ⊤ :=
  (effective_iff h.mhs).mpr h.effective

lemma piece (h : Stage Y) {M : MHS n} (hm : Y.HasMHS id M) :
    ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1 := by
  intro i hi
  apply h.effective
  intro he
  apply hi
  refine eq_bot_iff.mpr ((show M.piece i ≤ Y.hodgePiece id i from ?_).trans he.le)
  intro x hx
  apply RSys.mem_hodgePiece.mpr
  intro t
  rw [hm.act]
  exact mem_hodgeSpace.mp (M.action_spec i hx) t

lemma of_comparison {p : RSys.Pred qbar HT} (hc : p.TensorClosed)
    (comp : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] (Z : HSys a),
      p Z → Z.ArchComparison) (hy : p Y)
    (he : ∀ i, Y.hodgePiece id i ≠ ⊥ → 0 ≤ i.1) : Stage Y where
  effective := he
  weights := (comp Y hy).weights
  polar := of_family hc comp hy
  group_eq := (comp Y hy).group_eq_of_qbar rfl
  generic := (comp Y hy).generic

lemma of_filtration {p : RSys.Pred qbar HT} (hc : p.TensorClosed)
    (comp : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] (Z : HSys a),
      p Z → Z.ArchComparison) (hy : p Y) (he : Y.F id 0 = ⊤) : Stage Y :=
  of_comparison hc comp hy ((effective_iff (comp Y hy).weights.mhs).mp he)

def block (h : Stage Y) : BlockPolar Y.group :=
  Arch.block Y h.weights h.polar (Y.mt_le_group id)

end Stage
end PeriodFactor.Numbers.Arch
