import PathAdapter
import UpstreamTraverse
import UpstreamStraight

/-! Instantiate the traversal laws with actual holonomy on the punctured line. -/
noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence
open Curves Curves.Series Groups MixedTate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000

theorem lines_of_pathMatrix [FreeLine] (P : RSys.Pred qbar HT)
    (geo : ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (p : ι ↪ ℂ),
      (∀ i, p i ∈ qbar) → ∀ n : ℕ, P (pathMatrix p (0,1) (1,-1) n).toSys) : Lines P := by
  intro ι dec fin p hp
  have hpq : ∀ i, p i ∈ qbar := fun i => mem_algebraicClosure_iff.mpr (hp i)
  refine laws_of_traverses P p hp (IsTraverse p)
    (fun q => Tangent.forward q) (fun q => Tangent.straight q) UnitLaws ?_ ?_ ?_ ?_ ?_
    (start_visit p) (straight_unit p) ?_ (visit_inertia p) ?_
  · intro q G A h
    exact ⟨h.nil, h.deriv, h.zero, h.one⟩
  · intro x y z W V h k
    exact IsTraverse.mul h k
  · intro x y V h
    exact IsTraverse.antipode h
  · intro x y V h
    exact IsTraverse.shuffle h
  · intro x y hx he
    exact change_ordinary p ((mem_poleDomain p _).mpr hx) he
  · intro a b hab ha hb hp' ho
    exact straight_between p hab ha hb hp' ho
  · intro n
    obtain ⟨M, hm, hd, hb⟩ := path_betti P p n (geo p hpq n)
    exact ⟨M, hm, hd, hb⟩

end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.lines_of_pathMatrix
