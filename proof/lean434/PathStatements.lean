import OAI.NumberTheory.Transcendence.Curves.Integrals.Straight
import OAI.NumberTheory.Transcendence.Curves.Integrals.PathOps

/-! Interface for comparison with the local numerical argument. These
are the definitions from SegmentODE, BettiTransfer, SegmentBetti and
PathStatements with upstream imports. -/
noncomputable section
namespace PeriodFactor.Numbers
open Set Filter Topology

variable {α : Type}

/-- A word starting at a nonzero pole, in reverse chronological order. -/
def StartsRegular (p : α → ℂ) (l : List α) : Prop :=
  ∃ a, l.getLast? = some a ∧ p a ≠ 0

/-- The four analytic laws used in the comparison. No conditions are imposed on
a coefficient at a singular endpoint or on the regularization of divergent words. -/
structure SegmentODE (p : α → ℂ) (F : ℝ → List α → ℂ) (S : List α → ℂ) : Prop where
  nil : ∀ t ∈ Ioo (0:ℝ) 1, F t [] = 1
  deriv : ∀ i l, StartsRegular p (i :: l) → ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun s => F s (i :: l)) (F t l / ((t:ℂ) - p i)) t
  zero : ∀ i l, StartsRegular p (i :: l) →
    Tendsto (fun t => F t (i :: l)) (𝓝[>] 0) (𝓝 0)
  one : ∀ i l, StartsRegular p (i :: l) → p i ≠ 1 →
    Tendsto (fun t => F t (i :: l)) (𝓝[<] 1) (𝓝 (S (i :: l)))


end PeriodFactor.Numbers

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Curves Curves.Series Groups MixedTate
open Matrix

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev bettiSpace (M : TMatrix ι) : Submodule ℚ (ι → ℂ) :=
  Submodule.span ℚ (Set.range M.P.val.col)


end
namespace Segment
/-- Only the composition and reversal laws of traversal series are used.
The order of factors is the one for traversal from x through y to z. -/
structure Traverse (ι E : Type) where
  visit : E → E → Set (Words ℂ ι)
  join : ∀ {x y z W V}, W ∈ visit y z → V ∈ visit x y → W * V ∈ visit x z
  rev : ∀ {x y V}, V ∈ visit x y → antipode V ∈ visit y x


end Segment
end NumericalBridge

namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence
open Curves Curves.Series Groups MixedTate
open PeriodFactor.Numbers

abbrev Pt := ℂ × ℂˣ
abbrev startPt : Pt := (0,1)
abbrev endPt : Pt := (1,-1)

structure Laws {ι : Type} [DecidableEq ι] [Fintype ι]
    (P : RSys.Pred qbar HT) (p : ι ↪ ℂ) (T : Traverse ι Pt) : Prop where
  shuffle : ∀ {x y A}, A ∈ T.visit x y → IsShuffle A
  ordinary : ∀ c : ℂ, (∀ i, c ≠ p i) → ∀ u v : ℂˣ, 1 ∈ T.visit (c,u) (c,v)
  turn : ∀ c : ℂˣ, IsAlgebraic ℚ (c:ℂ) →
    ∃ L ∈ T.visit startPt (0,c), (∀ i, IsAlgebraic ℚ (Complex.exp (L [i]))) ∧
      ∀ w i, i ∈ w → p i ≠ 0 → L w = 0
  straight : (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t:ℂ) ≠ p i) →
    ∃ A ∈ T.visit startPt endPt, (∀ i, p i = 0 ∨ p i = 1 → A [i] = 0) ∧
      ∃ F, SegmentODE p F A
  affine : ∀ a b : ℂ, a ≠ b → IsAlgebraic ℚ a → IsAlgebraic ℚ b →
    (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, a + (t:ℂ) * (b-a) ≠ p i) →
    ∃ u v : ℂˣ, (u:ℂ) = b - a ∧ ∃ A ∈ T.visit (a,u) (b,v),
      (∀ i, p i = a ∨ p i = b → A [i] = 0) ∧
      ∃ F, SegmentODE (fun i => (p i - a)/(b-a)) F A
  loop : ∀ n (i : ι) (x : Pt), x.1 = p i →
    ∃ W ∈ T.visit x x, cut n W = IsNilpotent.exp (tatePeriod • (X i : TWords ℂ ι n))
  frame : ∀ n : ℕ, ∃ M : TMatrix (Curves.Word ι n), P M.toSys ∧
    (∀ i, M.deg i = ↑i.val.length) ∧
    ∀ W ∈ T.visit startPt endPt, (cut n W).coeff ∈ bettiSpace M

def Lines (P : RSys.Pred qbar HT) : Prop :=
  ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (p : ι ↪ ℂ), (∀ i, IsAlgebraic ℚ (p i)) →
    ∃ T : Traverse ι Pt, Laws P p T

end NumericalBridge.Segment
