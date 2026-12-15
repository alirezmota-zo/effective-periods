import PeriodFactor.Multiple
import PeriodFactor.Geometric

/-!
# Absolute convergence for increasing multiple zeta indices

At depth D, each gap gᵢ is bounded by its partial sum sᵢ and by the last
partial sum s_D. Thus the product of all the D-th roots of the gaps is
bounded by s_D. The extra power at the final index gives domination by
a product of D ordinary p-series with p = 1 + 1/D.
-/

noncomputable section
namespace PeriodFactor.Numbers

variable {d : ℕ} {n : Fin (d+1) → ℕ}

private theorem gap_estimate (hn : ∀ i, 0 < n i) (hl : 1 < n (Fin.last d))
    (g s : Fin (d+1) → ℝ) (hpos : ∀ i, 1 ≤ g i)
    (hs : ∀ i, g i ≤ s i) (hlast : ∀ i, g i ≤ s (Fin.last d)) :
    (∏ i, g i ^ (1 + ((↑(d+1 : ℕ) : ℝ))⁻¹)) ≤ ∏ i, s i ^ n i := by
  let L := Fin.last d
  let u : ℝ := ((↑(d+1 : ℕ) : ℝ))⁻¹
  have hg : ∀ i, 0 < g i := fun i ↦ lt_of_lt_of_le zero_lt_one (hpos i)
  have hs1 : ∀ i, 1 ≤ s i := fun i ↦ (hpos i).trans (hs i)
  have hroot : (∏ i, g i ^ u) ≤ s L := by
    calc
      _ ≤ ∏ _ : Fin (d+1), s L ^ u := Finset.prod_le_prod₀
          (fun i _ ↦ Real.rpow_nonneg (hg i).le _)
          (fun i _ ↦ Real.rpow_le_rpow (hg i).le (hlast i) (by unfold u; positivity))
      _ = s L := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Real.rpow_inv_natCast_pow (zero_le_one.trans (hs1 L)) (Nat.succ_ne_zero d)
  have hmain : (∏ i, s i) * s L ≤ ∏ i, s i ^ n i := by
    have heq : (∏ i, s i * (if i = L then s i else 1)) = (∏ i, s i) * s L := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ L)]
    rw [← heq]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro i _
      have hsi := zero_le_one.trans (hs1 i)
      split
      · exact mul_nonneg hsi hsi
      · exact mul_nonneg hsi zero_le_one
    · intro i _
      by_cases h : i = L
      · subst i
        rw [if_pos rfl, ← sq]
        exact pow_le_pow_right₀ (hs1 L) hl
      · rw [if_neg h, mul_one]
        simpa only [pow_one] using pow_le_pow_right₀ (hs1 i) (show 1 ≤ n i from hn i)
  change (∏ i, g i ^ (1 + u)) ≤ ∏ i, s i ^ n i
  simp_rw [fun i ↦ Real.rpow_add (hg i) 1 u, Real.rpow_one, Finset.prod_mul_distrib]
  exact le_trans (mul_le_mul (Finset.prod_le_prod₀ (fun i _ ↦ (hg i).le) (fun i _ ↦ hs i))
    hroot (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hg i).le _)
    (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (hs1 i))) hmain

theorem mzv_summable (hn : ∀ i, 0 < n i) (hl : 1 < n (Fin.last d)) :
    Summable (mzvTerm n) := by
  let p : ℝ := 1 + ((↑(d+1 : ℕ) : ℝ))⁻¹
  have hp : 1 < p := lt_add_of_pos_right _ (by positivity)
  have hsum : Summable (fun t : ℕ ↦ 1 / ((↑(t + 1 : ℕ) : ℝ) ^ p)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  apply Summable.of_nonneg_of_le _ _
    (multi_sum (fun _ : Fin (d+1) ↦ fun t : ℕ ↦ 1 / ((↑(t + 1 : ℕ) : ℝ) ^ p))
      (fun _ ↦ hsum)).1
  · intro a
    unfold mzvTerm
    exact Finset.prod_nonneg fun _ _ ↦ by positivity
  · intro a
    let g := fun i ↦ (↑(a i + 1 : ℕ) : ℝ)
    let s := fun i ↦ (↑(∑ j ∈ Finset.Iic i, (a j + 1 : ℕ)) : ℝ)
    have hle : ∀ i j, i ≤ j → g i ≤ s j := by
      intro i j hij
      exact Nat.cast_le.mpr (Finset.single_le_sum (f := fun t ↦ a t + 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr hij))
    simp only [mzvTerm, Finset.prod_div_distrib, Finset.prod_const_one]
    apply one_div_le_one_div_of_le
    · exact Finset.prod_pos fun _ _ ↦ by positivity
    · exact gap_estimate hn hl g s (fun i ↦ by simp [g])
        (fun i ↦ hle i i le_rfl) (fun i ↦ hle i (Fin.last d) (Fin.le_last i))


/-- Every admissible increasing multiple zeta value is a numerical effective period. -/
theorem admissible_mzv_mem (hn : ∀ i, 0 < n i) (hl : 1 < n (Fin.last d)) :
    mzv n ∈ P := mzv_mem hn (mzv_summable hn hl)

end PeriodFactor.Numbers
