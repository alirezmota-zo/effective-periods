import BettiRows

/-! # All branches of a Kummer extension have the same rational Betti space -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers Matrix
open OAI.NumberTheory.Transcendence (qbar tatePeriod)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 260000

theorem same_exp_span {x y : ℂ} (h : Complex.exp x = Complex.exp y) :
    bettiSpace (TMatrix.step 0 x) ≤ bettiSpace (TMatrix.step 0 y) := by
  obtain ⟨n,rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  let M := TMatrix.step 0 y
  have hcol (i : Fin 2) : M.P.val.col i ∈ bettiSpace M :=
    Submodule.subset_span ⟨i,rfl⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · have e : (TMatrix.step 0 (y + n * tatePeriod)).P.val.col 0 = M.P.val.col 0 := by
      funext j
      fin_cases j <;> rfl
    change (TMatrix.step 0 (y + n * tatePeriod)).P.val.col 0 ∈ bettiSpace M
    rw [e]
    exact hcol 0
  · have e : (TMatrix.step 0 (y + n * tatePeriod)).P.val.col 1 =
        M.P.val.col 1 + (n:ℚ) • M.P.val.col 0 := by
      funext j
      fin_cases j <;> simp [Matrix.col,M,TMatrix.step_P,Rat.smul_def]
    change (TMatrix.step 0 (y + n * tatePeriod)).P.val.col 1 ∈ bettiSpace M
    rw [e]
    exact (show M.P.val.col 1 + (n:ℚ) • M.P.val.col 0 ∈ bettiSpace M from
      (bettiSpace M).add_mem (hcol 1) ((bettiSpace M).smul_mem (n:ℚ) (hcol 0)))

theorem kummer_branch {p : RSys.Pred qbar HT} (cl : p.TensorClosed) {x y : ℂ}
    (h : Complex.exp x = Complex.exp y) (hy : p (TMatrix.step 0 y).toSys) :
    p (TMatrix.step 0 x).toSys :=
  betti_transfer_le cl _ _ hy (same_exp_span h.symm) rfl

end NumericalBridge
#print axioms NumericalBridge.kummer_branch
