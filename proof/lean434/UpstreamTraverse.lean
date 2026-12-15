import OAI.NumberTheory.Transcendence.Curves.Integrals.Straight
import OAI.NumberTheory.Transcendence.Curves.Integrals.PathOps

/-! Tangential paths for arbitrary finite alphabets. All references in
this file are to upstream declarations. No local comparison postulate is used. -/
noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence
open Curves Curves.Series MixedTate Groups
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {ι : Type} [Finite ι]

/-- The constant ordinary path identifies any two directions at the same
ordinary point. -/
theorem change_ordinary (p : ι ↪ ℂ) {x y : Endpoint ℂ}
    (hx : x.1 ∈ poleDomain p) (hxy : x.1 = y.1) : IsTraverse p x y 1 := by
  obtain ⟨a, u⟩ := x
  obtain ⟨b, v⟩ := y
  change a = b at hxy
  subst b
  rw [IsTraverse.ordinary_iff (x := (a,u)) (y := (a,v)) hx hx]
  exact ⟨.refl _, by simp [poleHolonomy]⟩

theorem change_origin (p : ι ↪ ℂ) (c : ℂˣ) (i : ι) (hi : p i = 0) :
    IsTraverse p (0,1) (0,c) (Series.exp (Complex.log (c:ℂ) • (X i : Words ℂ ι))) := by
  rw [← Tangent.residue_eq_X p 0 i hi.symm]
  exact IsTraverse.change_direction p (0,1) (0,c) rfl (Complex.log c)
    (by simp [Complex.exp_log c.ne_zero])

/-- The same construction works whether or not zero is a puncture. The
one-letter exponentials are c at the zero pole and one everywhere else. -/
theorem start_visit (p : ι ↪ ℂ) (c : ℂˣ) (hc : IsAlgebraic ℚ (c:ℂ)) :
    ∃ L : Words ℂ ι, IsTraverse p (0,1) (0,c) L ∧ IsShuffle L ∧
      (∀ i, IsAlgebraic ℚ (Complex.exp (L [i]))) ∧
      ∀ (w : List ι) i, i ∈ w → p i ≠ 0 → L w = 0 := by
  let L := Series.exp (Complex.log (c:ℂ) • Tangent.residue p 0)
  have h : IsTraverse p (0,1) (0,c) L :=
    IsTraverse.change_direction p (0,1) (0,c) rfl (Complex.log c)
      (by simp [Complex.exp_log c.ne_zero])
  refine ⟨L, h, h.shuffle, ?_, fun w i hi hn =>
    Tangent.exp_residue_vanish p 0 (Complex.log c) w i hi hn⟩
  intro i
  rw [h.exp_single i]
  by_cases hi : p i = 0
  · rw [hi, Endpoint.gap_eq (0,c), Endpoint.gap_eq (0,(1:ℂˣ))]
    simpa only [Units.val_one, div_one] using hc
  · have hne : (0 : ℂ) ≠ p i := fun e => hi e.symm
    rw [Endpoint.gap_ne (0,c) hne, Endpoint.gap_ne (0,(1:ℂˣ)) hne,
        div_self (sub_ne_zero.mpr hne)]
    exact isAlgebraic_one

/-- One actual positive winding, explicitly in the nilpotent exponential
convention of the finite column construction. -/
theorem visit_inertia (p : ι ↪ ℂ) (x : Endpoint ℂ) (i : ι) (hx : x.1 = p i) (n : ℕ) :
    ∃ W : Words ℂ ι, IsTraverse p x x W ∧
      cut n W = IsNilpotent.exp (tatePeriod • (X i : TWords ℂ ι n)) := by
  refine ⟨_, IsTraverse.inertia p x i hx, ?_⟩
  rw [cut, trunc_exp, map_smul, trunc_X]
  exact Series.exp_eq_nilpotent_exp (by simp)

variable [DecidableEq ι]

/-- The ordinary path matrix realizes the rational space of actual traversals. -/
theorem path_betti [FreeLine] (P : RSys.Pred qbar HT) (p : ι ↪ ℂ) (n : ℕ)
    (geo : P (pathMatrix p (0,1) (1,-1) n).toSys) :
    ∃ M : TMatrix (Curves.Word ι n), P M.toSys ∧
      (∀ j, M.deg j = (j.val.length : ℤ)) ∧
      ∀ W, IsTraverse p (0,1) (1,-1) W →
        (trunc (Bound.le_top _) W).coeff ∈ M.bet := by
  refine ⟨pathMatrix p (0,1) (1,-1) n, geo, fun j => rfl, ?_⟩
  intro W hW
  exact (pathMatrix_mem_bet p (0,1) (1,-1) _).mpr (hW.mem n)

end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.change_ordinary
#print axioms NumericalBridge.Segment.change_origin
#print axioms NumericalBridge.Segment.start_visit
#print axioms NumericalBridge.Segment.visit_inertia
#print axioms NumericalBridge.Segment.path_betti
