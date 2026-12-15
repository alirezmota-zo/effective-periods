import PeriodFactor.HarmonicBase

/-! Controlling the regularization error and taking finite linear combinations of limits. -/
noncomputable section
namespace PeriodFactor.Harmonic
open Filter Finset Topology

def good : List ℕ → Bool
  | [] => true
  | a::v => decide (1 < a) && v.all (fun b => decide (0 < b))

theorem good_adm {u : List ℕ} (h : good u = true) : Adm u := by
  cases u with
  | nil => simp [Adm]
  | cons a u =>
    simp [good] at h
    refine ⟨?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | e
      · exact lt_trans Nat.zero_lt_one h.1
      exact h.2 i e
    · intro b v e
      rw [← (List.cons.inj e).1]
      exact h.1

theorem H_tendsto {u : List ℕ} (hu : Summable (A u)) :
    Tendsto (H u) atTop (𝓝 (Z u)) :=
  hu.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem H_le_Z {u : List ℕ} (hu : Summable (A u)) (n : ℕ) : H u n ≤ Z u :=
  hu.sum_le_tsum (range (n+1)) (fun i _ => A_nonneg _ i)

theorem weighted {a : ℕ} {w : List ℕ} (hw : Summable (A w))
    (h₁ : Summable (A [a,1])) (h₂ : Summable (A [a+1])) :
    Summable (fun i => A (a::w) i * H [1] i) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (A_nonneg _ _) (H_nonneg _ _)) _
    ((h₁.add h₂).mul_left (Z w))
  intro i
  change _ ≤ Z w * (A [a,1] i + A [a+1] i)
  cases i with
  | zero => simp
  | succ i =>
    rw [A_succ,H_succ,A_succ,A_succ,A_succ,H_nil,pow_one,pow_succ]
    have ht : 0 ≤ H [1] i := H_nonneg _ _
    calc
      _ ≤ (Z w / (i+1:ℝ)^a) * (H [1] i + 1 / (i+1:ℝ)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (H_le_Z hw i)
          (by positivity)) (by positivity)
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

def terms (l : List (List ℕ)) (n : ℕ) : ℝ := (l.map (fun w => H w n)).sum

def total (l : List (List ℕ)) : ℝ := (l.map Z).sum

theorem tendsto_terms {l : List (List ℕ)} (h : ∀ w ∈ l, Summable (A w)) :
    Tendsto (terms l) atTop (𝓝 (total l)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons a l ih =>
    have ha := H_tendsto (h a (by simp))
    have hl := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    simpa [terms,total] using! ha.add hl

theorem tri_flip (u v : List ℕ) (N : ℕ) : tri u v N = tri v u N := by
  apply Finset.sum_congr rfl
  intro n _
  unfold conv
  rw [← Finset.sum_range_reflect (fun i => A u i * A v (n-i)) (n+1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show n+1-1-i = n-i by omega, show n-(n-i) = i by omega,mul_comm]

end PeriodFactor.Harmonic
