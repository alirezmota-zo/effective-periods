import SegmentAll
import GeometricLines

/-! All numerical and analytic steps over the actual upstream path objects.
The embedding of the mixed Tate predicate is separated from the theorem
about path matrices. These are exactly the predicate-level arguments
supplied by MTGeo and MTPaths. -/
noncomputable section
namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Curves Groups MixedTate Upstream Segment
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

def PathsIn (q : RSys.Pred qbar HT) : Prop :=
  ∀ {α : Type} [Finite α] [DecidableEq α] {p : α ↪ ℂ} {x y : Endpoint ℂ},
    (∀ i, p i ∈ qbar) → x.Over qbar → y.Over qbar →
    ∀ n, q (pathMatrix p x y n).toSys

theorem lines_of_paths [FreeLine] {p q : RSys.Pred qbar HT}
    (hq : q ≤ p) (paths : PathsIn q) : Lines p := by
  apply lines_of_pathMatrix p
  intro ι dec fin f hf n
  exact hq _ _ _ _ (paths (p := f) (x := (0,1)) (y := (1,-1)) hf
    ⟨qbar.zero_mem,qbar.one_mem⟩ ⟨qbar.one_mem,qbar.neg_mem qbar.one_mem⟩ n)

theorem finiteSource_of_paths [FreeLine] {p q : RSys.Pred qbar HT}
    (h : Core p) (hq : q ≤ p) (paths : PathsIn q) : FiniteSource p :=
  finite_of_geometry h (lines_of_paths hq paths)

theorem hasFiniteSource_of_paths [FreeLine] {p q : RSys.Pred qbar HT}
    (h : Core p) (hq : q ≤ p) (paths : PathsIn q) : HasFiniteSource :=
  ⟨p,finiteSource_of_paths h hq paths⟩

end NumericalBridge
#check @NumericalBridge.hasFiniteSource_of_paths
#print axioms NumericalBridge.lines_of_paths
#print axioms NumericalBridge.finiteSource_of_paths
#print axioms NumericalBridge.hasFiniteSource_of_paths
