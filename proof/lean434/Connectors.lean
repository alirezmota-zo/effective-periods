import SegmentBetti
import PathStatements
import SegmentWaypoint
import SegmentGaps
import SegmentRotation

/-! Two straight segments and one change at the source suffice for each
connector. The intermediate point is ordinary and has no tangent cost. -/
noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence
open Curves Curves.Series Groups MixedTate
open PeriodFactor.Numbers
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {P : RSys.Pred qbar HT} {p : ι ↪ ℂ} {T : Traverse ι Pt}

theorem Laws.connector (H : Laws P p T) (alg : ∀ i, IsAlgebraic ℚ (p i)) (i : ι) :
    ∃ r : Pt, r.1 = p i ∧ ∃ C ∈ T.visit startPt r, Bounded C := by
  obtain ⟨c,hc,h0,hi,off,first,second⟩ := exists_waypoint p 0 (p i)
  obtain ⟨u,v,hu,A,hA,zA,F,fA⟩ := H.affine _ _ h0.symm isAlgebraic_zero hc first
  obtain ⟨s,t,_,B,hB,zB,G,fB⟩ := H.affine _ _ hi hc (alg i) second
  obtain ⟨L,hL,he,hz⟩ := H.turn u (by rw [hu,sub_zero]; exact hc)
  have a : Bounded A := scaled_mem p alg isAlgebraic_zero hc h0.symm first (H.shuffle hA) zA fA
  have b : Bounded B := scaled_mem p alg hc (alg i) hi second (H.shuffle hB) zB fB
  have l : Bounded L := rotation_mem p (H.shuffle hL) he hz
  have h := T.join hB (T.join (H.ordinary c off v s) (T.join hA hL))
  rw [one_mul] at h
  exact ⟨(p i,t),rfl,_,h,b.mul (a.mul l)⟩

theorem Laws.adapt (H : Laws P p T) (alg : ∀ i, IsAlgebraic ℚ (p i))
    {A : Words ℂ ι} (ha : A ∈ T.visit startPt endPt) (d : ℕ) :
    ∃ C : ι → Words ℂ ι, ∃ hc : ∀ i, IsShuffle (C i),
      (∀ i, Bounded (C i)) ∧ Represented P (adapted A C (H.shuffle ha) hc d) := by
  classical
  choose r hr C hC b using H.connector alg
  have hc := fun i => H.shuffle (hC i)
  obtain ⟨M,hm,hd,hb⟩ := H.frame d
  have e := T.betti_eq (H.shuffle ha) hc ha hC (fun i => H.loop d i (r i) (hr i)) M hb
  exact ⟨C,hc,b,M,hm,e.symm.le,funext hd⟩

end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.Laws.connector
#print axioms NumericalBridge.Segment.Laws.adapt
