import SegmentColumns

/-!
# Kummer quotients of adapted path matrices

Project to one degree-one coordinate followed by the empty word.
The remaining columns have strictly positive degree, so triangularity
makes this projection a morphism on both sides of the comparison.
-/

noncomputable section
namespace NumericalBridge.Segment
open Matrix
open OAI.NumberTheory.Transcendence Curves Curves.Series Groups MixedTate

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000

variable {ι : Type} [DecidableEq ι] [Fintype ι] {p : RSys.Pred qbar HT}

/-- A degree-one coordinate over a unique degree-zero coordinate defines a
two-dimensional quotient, provided every other coordinate has positive degree. -/
theorem kummer_projection (cl : p.TensorClosed) (Y : TMatrix ι) (hy : p Y.toSys)
    (j o : ι) (hj : Y.deg j = 1) (ho : Y.deg o = 0)
    (hpos : ∀ k, k ≠ o → 1 ≤ Y.deg k) :
    p (TMatrix.step 0 (Y.P.val j o)).toSys := by
  have hjo : j ≠ o := fun h => by rw [h,ho] at hj; contradiction
  let a : Fin 2 → ι := ![j,o]
  let M : Matrix (Fin 2) ι ℂ := .of fun r s => if a r = s then 1 else 0
  let T := TMatrix.step 0 (Y.P.val j o)
  have hr : IsRationalPoint ℚ M := by
    apply isRationalPoint_matrix_iff.mpr
    intro r s σ _
    change σ (M r s) = M r s
    simp [M]
  have hd : ShiftHomog T.deg Y.deg 0 M := by
    intro r s e
    rw [show M r s = if a r = s then 1 else 0 from rfl,ite_eq_right]
    rintro rfl
    apply e
    fin_cases r <;> simp [T,TMatrix.step_deg,a,hj,ho]
  have he : T.P.val * M = M * Y.P.val := by
    ext r s
    have hrow : (M * Y.P.val) r s = Y.P.val (a r) s := by
      simp [M,Matrix.mul_apply]
    rw [hrow]
    by_cases hs : s = o
    · subst s
      have heo : Y.P.val o o = 1 := by
        rw [Y.triangular o o le_rfl,ite_eq_left rfl,ho,zpow_zero]
      fin_cases r <;> simp [T,TMatrix.step_P,Matrix.mul_apply,Fin.sum_univ_succ,M,a,hjo,heo]
    · have heo : Y.P.val o s = 0 := by
        rw [Y.triangular o s (by rw [ho]; exact le_trans zero_le_one (hpos s hs)),
          ite_eq_right (Ne.symm hs)]
      have hej : Y.P.val j s = if j = s then tatePeriod else 0 := by
        rw [Y.triangular j s (by rw [hj]; exact hpos s hs),hj,zpow_one]
      fin_cases r <;>
        simp [T,TMatrix.step_P,Matrix.mul_apply,Fin.sum_univ_succ,M,a,Ne.symm hs,heo,hej] <;>
        by_cases hjs : j = s <;> simp [hjs]
  have hs : Function.Surjective M.mulVec := by
    intro v
    refine ⟨fun s => if s = j then v 0 else v 1,?_⟩
    funext r
    have hrow (u : ι → ℂ) : (M *ᵥ u) r = u (a r) := by
      simp [M,Matrix.mulVec,dotProduct]
    rw [hrow]
    fin_cases r <;> simp [a,Ne.symm hjo]
  apply cl.subquotient hy
  refine ⟨.of ι,Y.toSys,1,M,?_,by intro x y e; simpa using e,
    TMatrix.isHom_of_period M hr hd he,hs⟩
  refine ⟨isRationalPoint_one,?_,fun _ => by simp⟩
  rw [RSys.dR,Matrix.mul_one,Units.mul_inv]
  exact isRationalPoint_one

/-- The degree-one adapted matrix already contains each Kummer constituent. -/
theorem kummer (cl : p.TensorClosed) (A : Words ℂ ι) (C : ι → Words ℂ ι)
    (ha : IsShuffle A) (hc : ∀ i, IsShuffle (C i))
    (h : p (adapted A C ha hc 1).toSys) (i : ι) :
    p (TMatrix.step 0 (A [i])).toSys := by
  let j : Curves.Word ι 1 := ⟨[i],le_rfl⟩
  let o : Curves.Word ι 1 := ⟨[],Nat.zero_le 1⟩
  have he : (adapted A C ha hc 1).P.val j o = A [i] := by
    rw [adapted_entry]
    change tatePeriod ^ ([] : List ι).length * column A C [] [i] = _
    rw [column_nil,List.length_nil,pow_zero,one_mul]
  rw [← he]
  apply kummer_projection cl _ h j o rfl rfl
  intro k hk
  change 1 ≤ (k.val.length : ℤ)
  have hne : k.val ≠ [] := fun e => hk (BWord.ext e)
  exact_mod_cast List.length_pos_of_ne_nil hne

end NumericalBridge.Segment

#print axioms NumericalBridge.Segment.kummer
