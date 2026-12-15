module

public import PeriodFactor.Numbers
public import Mathlib.Data.Real.Sign

@[expose] public section


/-!
# Local constancy for the Euclidean sign sum

The remainder sequence uses ordinary Euclidean remainders and alternating
signs. At a zero of the second polynomial the first two contributions cancel
throughout a neighbourhood, because the first polynomial and its remainder
agree at the point and have nonzero values. Common factors can be removed
at every point where the factor is nonzero.
-/

noncomputable section
namespace PeriodFactor.Numbers.Sturm
open Polynomial Filter Topology

def score : ℕ → ℝ[X] → ℝ[X] → ℝ → ℝ
  | 0, _, _, _ => 0
  | m+1, f, g, x => Real.sign (f.eval x * g.eval x) - score m g (f % g) x

theorem sign_local (f : ℝ[X]) {x : ℝ} (hf : f.eval x ≠ 0) :
    ∀ᶠ t in 𝓝 x, Real.sign (f.eval t) = Real.sign (f.eval x) := by
  rcases hf.lt_or_gt with h|h
  · filter_upwards [f.continuous.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact (Real.sign_of_neg ht).trans (Real.sign_of_neg h).symm
  · filter_upwards [f.continuous.continuousAt.eventually (lt_mem_nhds h)] with t ht
    exact (Real.sign_of_pos ht).trans (Real.sign_of_pos h).symm

theorem sign_mul (a b : ℝ) : Real.sign (a*b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · rcases lt_trichotomy b 0 with hb|hb|hb
    · rw [Real.sign_of_neg ha,Real.sign_of_neg hb,Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
      simp
    · simp [hb]
    · rw [Real.sign_of_neg ha,Real.sign_of_pos hb,Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb),
        mul_one]
  · simp [ha]
  · rcases lt_trichotomy b 0 with hb|hb|hb
    · rw [Real.sign_of_pos ha,Real.sign_of_neg hb,Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb),
        one_mul]
    · simp [hb]
    · rw [Real.sign_of_pos ha,Real.sign_of_pos hb,Real.sign_of_pos (mul_pos ha hb),one_mul]

theorem score_zeros (m : ℕ) (f : ℝ[X]) (x : ℝ) :
    score m f 0 x = 0 ∧ score m 0 f x = 0 := by
  induction m with
  | zero => simp [score]
  | succ m ih => simp [score,ih.1,ih.2,EuclideanDomain.mod_zero,EuclideanDomain.zero_mod]

theorem rem_left (d f g : ℝ[X]) : (d*f) % (d*g) = d * (f % g) := by
  by_cases hd : d = 0
  · simp [hd]
  by_cases hg : g = 0
  · simp [hg,EuclideanDomain.mod_zero]
  have hr : d*g ∣ d*f - d*(f%g) := by
    refine ⟨f/g,?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div,← mul_sub,sub_sub_cancel,mul_assoc]
  rw [Polynomial.mod_eq_of_dvd_sub hr]
  by_cases hf : f % g = 0
  · rw [hf,mul_zero,EuclideanDomain.zero_mod]
  apply (Polynomial.mod_eq_self_iff (mul_ne_zero hd hg)).mpr
  apply degree_lt_degree
  rw [natDegree_mul hd hf,natDegree_mul hd hg]
  exact Nat.add_lt_add_left (natDegree_lt_natDegree hf (degree_mod_lt f hg)) _

theorem mul_score (m : ℕ) (f g d : ℝ[X]) {x : ℝ} (hd : d.eval x ≠ 0) :
    score m (d*f) (d*g) x = score m f g x := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [score,score,rem_left,ih,eval_mul,eval_mul,mul_mul_mul_comm,sign_mul,
      Real.sign_of_pos (mul_self_pos.mpr hd),one_mul]

theorem local_score_or_zero (m : ℕ) (f g : ℝ[X]) {x : ℝ} (hf : f.eval x ≠ 0)
    (hm : g = 0 ∨ g.natDegree + 2 ≤ m) :
    ∀ᶠ t in 𝓝 x, score m f g t = score m f g x := by
  induction m using Nat.strong_induction_on generalizing f g with
  | h m ih =>
    by_cases hg : g = 0
    · subst g
      exact Eventually.of_forall fun t =>
        (score_zeros m f t).1.trans (score_zeros m f x).1.symm
    have hm' := hm.resolve_left hg
    obtain _|_|m := m
    · omega
    · omega
    have hr : f % g = 0 ∨ (f % g).natDegree + 2 ≤ m + 1 := by
      by_cases h : f % g = 0
      · exact Or.inl h
      · have := natDegree_lt_natDegree h (degree_mod_lt f hg)
        exact Or.inr (by omega)
    by_cases h : g.eval x = 0
    · have he : (f % g).eval x = f.eval x := by
        rw [EuclideanDomain.mod_eq_sub_mul_div,eval_sub,eval_mul,h,zero_mul,sub_zero]
      have hn : (f % g).eval x ≠ 0 := he ▸ hf
      have hr' : f % g ≠ 0 := fun hz => hn (hz ▸ eval_zero)
      have ht : g % (f % g) = 0 ∨ (g % (f % g)).natDegree + 2 ≤ m := by
        by_cases hz : g % (f % g) = 0
        · exact Or.inl hz
        have := natDegree_lt_natDegree hz (degree_mod_lt g hr')
        have := hr.resolve_left hr'
        exact Or.inr (by omega)
      filter_upwards [ih m (by omega) _ _ hn ht, sign_local f hf, sign_local _ hn]
        with t hi hft hrt
      simp only [score,sign_mul,hi,hft,hrt,he]
      ring
    · filter_upwards [ih (m+1) (by omega) _ _ h hr,sign_local f hf,sign_local g h]
        with t hi hft hgt
      conv_lhs => rw [score,sign_mul,hft,hgt,hi]
      conv_rhs => rw [score,sign_mul]

theorem local_score (m : ℕ) (f g : ℝ[X]) {x : ℝ} (hf : f.eval x ≠ 0)
    (hm : g.natDegree + 2 ≤ m) : ∀ᶠ t in 𝓝 x, score m f g t = score m f g x :=
  local_score_or_zero m f g hf (Or.inr hm)

end PeriodFactor.Numbers.Sturm
