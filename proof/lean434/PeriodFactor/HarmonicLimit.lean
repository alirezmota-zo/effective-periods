import PeriodFactor.HarmonicStuffle
import Mathlib.Tactic.Linarith

/-!
# Removing the divergent boundary of one harmonic factor

Rectangular and triangular truncations differ by a sum over the
boundary strip. Each strip at a fixed index tends to zero. The weight
H [1] i dominates the entire strip uniformly in the truncation.
-/

noncomputable section
namespace PeriodFactor.Harmonic
open Finset Filter Topology

private theorem increment (n i : ℕ) :
    H [1] (n+i) - H [1] n = ∑ j ∈ range i, 1 / ((↑(n+j) : ℝ) + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_succ,H_succ,A_succ,H_nil,pow_one,sum_range_succ,← ih]
    ring

theorem strip_bounds {i n : ℕ} (hi : i ≤ n) :
    0 ≤ H [1] n - H [1] (n-i) ∧ H [1] n - H [1] (n-i) ≤ H [1] i := by
  have e := increment (n-i) i
  rw [Nat.sub_add_cancel hi] at e
  rw [e]
  constructor
  · exact sum_nonneg fun _ _ => by positivity
  · have h := increment 0 i
    rw [Nat.zero_add,show H [1] 0 = 0 by simp [H],sub_zero] at h
    rw [h]
    refine sum_le_sum fun j _ => one_div_le_one_div_of_le (by positivity) ?_
    simp

theorem strip_limit (i : ℕ) :
    Tendsto (fun n => H [1] n - H [1] (n-i)) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => H [1] (n+i) - H [1] n) atTop (𝓝 0) := by
    simp_rw [increment]
    have ht (j : ℕ) (_ : j ∈ range i) :
        Tendsto (fun n : ℕ => 1 / ((↑(n+j) : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat j)
    simpa using tendsto_finset_sum (range i) ht
  apply (hz.comp (tendsto_sub_atTop_nat i)).congr'
  filter_upwards [eventually_ge_atTop i] with n hn
  simp only [Function.comp_apply,Nat.sub_add_cancel hn]

private theorem dominated_diagonal {f : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hb : Summable b) (hpos : ∀ i, 0 ≤ b i)
    (h : ∀ n i, i ≤ n → 0 ≤ f n i ∧ f n i ≤ b i)
    (ht : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ range (n+1), f n i) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall fun n => lt_of_lt_of_le hx (sum_nonneg fun i hi =>
      (h n i (Nat.le_of_lt_succ (mem_range.mp hi))).1)
  intro x hx
  let B := ∑' i, b i
  obtain ⟨m,hm⟩ := ((tendsto_order.1 hb.hasSum.tendsto_sum_nat).1 (B-x)
    (sub_lt_self B hx)).exists
  change B-x < ∑ i ∈ range m, b i at hm
  have hlim : Tendsto (fun n => ∑ i ∈ range m, (b i - f n i)) atTop
      (𝓝 (∑ i ∈ range m, b i)) := by
    have he (i : ℕ) (_ : i ∈ range m) :
        Tendsto (fun n => b i - f n i) atTop (𝓝 (b i - 0)) :=
      tendsto_const_nhds.sub (ht i)
    simpa using tendsto_finset_sum (range m) he
  filter_upwards [(tendsto_order.1 hlim).1 _ hm, eventually_ge_atTop m] with n hn hmn
  have hle : (∑ i ∈ range m, (b i - f n i)) ≤ ∑ i ∈ range (n+1), (b i - f n i) := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_
    intro i hi _
    exact sub_nonneg.mpr (h n i (Nat.le_of_lt_succ (mem_range.mp hi))).2
  have hf : (∑ i ∈ range (n+1), b i) ≤ B :=
    hb.sum_le_tsum _ (fun i _ => hpos i)
  have hlt := lt_of_lt_of_le hn hle
  rw [sum_sub_distrib] at hlt
  linarith only [hlt,hf]

theorem tri_boundary {u : List ℕ} (hu : Summable (fun i => A u i * H [1] i)) :
    Tendsto (fun N => H u N * H [1] N - tri u [1] N) atTop (𝓝 0) := by
  let f (n i : ℕ) := A u i * (H [1] n - H [1] (n-i))
  have he (n : ℕ) : H u n * H [1] n - tri u [1] n = ∑ i ∈ range (n+1), f n i := by
    rw [tri_sum,show H u n = ∑ i ∈ range (n+1), A u i from rfl,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm
  simp_rw [he]
  apply dominated_diagonal hu (fun i => mul_nonneg (A_nonneg _ _) (H_nonneg _ _))
  · intro n i hi
    exact ⟨mul_nonneg (A_nonneg _ _) (strip_bounds hi).1,
      mul_le_mul_of_nonneg_left (strip_bounds hi).2 (A_nonneg _ _)⟩
  · intro i
    simpa only [f,mul_zero] using (strip_limit i).const_mul (A u i)

end PeriodFactor.Harmonic
