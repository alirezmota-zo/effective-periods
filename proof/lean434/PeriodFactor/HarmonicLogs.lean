import PeriodFactor.Application

/-!
# Rationally independent generators for logarithms

The Tate period and log 2 can be kept in a rational basis chosen from
the logarithms of algebraic numbers, allowing every branch. Rational
linear combinations belong to any k-subalgebra containing the basis.
-/

noncomputable section
namespace PeriodFactor.Numbers

private theorem tau_smul_ne_logTwo (q : ℚ) : q • (tau : ℂ) ≠ (logTwo : ℂ) := by
  have ht : (tau : ℂ).re = 0 := by simp [coe_tau]
  have hl : (logTwo : ℂ) = (Real.log 2 : ℝ) := by
    rw [coe_logTwo,Complex.ofReal_log (by norm_num),Complex.ofReal_ofNat]
  intro h
  have e := congrArg Complex.re h
  rw [Complex.re_qsmul,ht,smul_zero,hl,Complex.ofReal_re] at e
  exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne e

theorem tau_logTwo_independent : LinearIndepOn ℚ id {(tau : ℂ), (logTwo : ℂ)} := by
  apply linearIndepOn_id_pair _ tau_smul_ne_logTwo
  exact fun h => tau_ne_zero (Subtype.ext h)

theorem exists_log_generators :
    ∃ L : Set ℂ, (logTwo : ℂ) ∈ L ∧
      (∀ x ∈ L, IsAlgebraic ℚ (Complex.exp x)) ∧
      LinearIndependent ℚ (fun x : ↥(insert (tau : ℂ) L) => (x : ℂ)) ∧
      (tau : ℂ) ∉ L ∧
      ∀ z : ℂ, IsAlgebraic ℚ (Complex.exp z) →
        z ∈ Submodule.span ℚ (insert (tau : ℂ) L) := by
  let G := {x : ℂ | IsAlgebraic ℚ (Complex.exp x)}
  have h : {(tau : ℂ), (logTwo : ℂ)} ⊆ G := by
    rintro x (rfl | hx)
    · change IsAlgebraic ℚ (Complex.exp (tau : ℂ))
      rw [coe_tau,Complex.exp_two_pi_mul_I]
      exact isAlgebraic_one
    · obtain rfl := Set.mem_singleton_iff.mp hx
      change IsAlgebraic ℚ (Complex.exp (logTwo : ℂ))
      rw [coe_logTwo,Complex.exp_log (by norm_num : (2:ℂ) ≠ 0)]
      simpa using (isAlgebraic_rat ℚ (A := ℂ) 2)
  have hi := tau_logTwo_independent
  let B := hi.extend h
  have ht : (tau : ℂ) ∈ B := hi.subset_extend h (Set.mem_insert _ _)
  have hl : (logTwo : ℂ) ∈ B := hi.subset_extend h (Set.mem_insert_of_mem _ rfl)
  have hne : (tau : ℂ) ≠ (logTwo : ℂ) := by simpa only [one_smul] using tau_smul_ne_logTwo 1
  refine ⟨B \ {(tau : ℂ)}, ⟨hl,hne.symm⟩, fun _ hx => hi.extend_subset h hx.1,
    ?_, fun hx => hx.2 rfl, ?_⟩
  · rw [Set.insert_diff_singleton,Set.insert_eq_of_mem ht]
    exact hi.linearIndepOn_extend h
  · rw [Set.insert_diff_singleton,Set.insert_eq_of_mem ht]
    exact fun _ hz => hi.subset_span_extend h hz

theorem log_mem_of_span {L : Set ℂ} {S : Subalgebra k ℂ} (htau : (tau : ℂ) ∈ S)
    (hL : ∀ x ∈ L, x ∈ S) {z : ℂ}
    (hz : z ∈ Submodule.span ℚ (insert (tau : ℂ) L)) : z ∈ S := by
  have hs : Submodule.span ℚ (insert (tau : ℂ) L) ≤ S.toSubmodule.restrictScalars ℚ := by
    apply Submodule.span_le.mpr
    rintro x (rfl | hx)
    · exact htau
    · exact hL x hx
  exact hs hz

end PeriodFactor.Numbers
