import PeriodFactor.HarmonicBase

/-!
# Stuffle products and triangular truncation

Rectangular truncations agree exactly with stuffles. Triangular
truncations have the same limit on pairs of convergent words.
-/
noncomputable section
namespace PeriodFactor.Harmonic
open Finset Filter Topology

theorem tri_sum (u v : List ℕ) (N : ℕ) :
    tri u v N = ∑ i ∈ range (N+1), A u i * H v (N-i) := by
  induction N with
  | zero => simp [tri,conv,H]
  | succ N ih =>
    have step : tri u v (N+1) = tri u v N + conv (A u) (A v) (N+1) :=
      sum_range_succ _ _
    rw [step,ih,conv,sum_range_succ (n := N+1),sum_range_succ (n := N+1),← add_assoc,
      ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have eq : N+1-i = N-i+1 := by rw [mem_range] at hi; omega
      rw [eq,H_succ,mul_add]
    · simp [H]

theorem tri_tendsto {u v : List ℕ} (hu : Summable (A u)) (hv : Summable (A v)) :
    Tendsto (tri u v) atTop (𝓝 (Z u * Z v)) := by
  have hs := hu.mul_of_nonneg hv (A_nonneg u) (A_nonneg v)
  have hc : Summable (conv (A u) (A v)) :=
    summable_sum_mul_range_of_summable_mul hs
  have e : Z u * Z v = ∑' n, conv (A u) (A v) n :=
    hu.tsum_mul_tsum_eq_tsum_sum_range hv hs
  rw [e]
  exact hc.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private def tot (l : List (List ℕ)) (n : ℕ) := (l.map (fun w => H w n)).sum

private theorem tot_step (a : ℕ) (l : List (List ℕ)) (n : ℕ) :
    tot (l.map (a::·)) (n+1) = tot (l.map (a::·)) n + tot l n / (n+1:ℝ)^a := by
  induction l with
  | nil => simp [tot]
  | cons w l ih =>
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,H_succ,A_succ,add_div]
    ring

private theorem rec_total (a b : ℕ) (u v : List ℕ) (n : ℕ) :
    tot (stuff (a::u) (b::v)) n =
      tot ((stuff u (b::v)).map (a::·)) n + tot ((stuff (a::u) v).map (b::·)) n +
      tot ((stuff u v).map ((a+b)::·)) n := by
  have e : stuff (a::u) (b::v) =
      (stuff u (b::v)).map (a::·) ++ (stuff (a::u) v).map (b::·) ++
      (stuff u v).map ((a+b)::·) := rfl
  rw [e]
  simp only [tot,List.map_append,List.sum_append]

private theorem tot_zero (a : ℕ) (l : List (List ℕ)) :
    tot (l.map (a::·)) 0 = 0 := by
  induction l <;> simp_all [tot,H]

theorem stuff_H (u v : List ℕ) (N : ℕ) :
    H u N * H v N = ((stuff u v).map (fun w => H w N)).sum := by
  change H u N * H v N = tot (stuff u v) N
  induction N generalizing u v with
  | zero =>
    cases u with
    | nil => simp [tot,stuff]
    | cons a u =>
      cases v with
      | nil => simp [tot,stuff,stuffStep]
      | cons b v => rw [rec_total,tot_zero,tot_zero,tot_zero]; simp [H]
  | succ n ih =>
    cases u with
    | nil => simp [tot,stuff]
    | cons a u =>
      cases v with
      | nil => simp [tot,stuff,stuffStep]
      | cons b v =>
        rw [H_succ,H_succ,A_succ,A_succ,rec_total,tot_step,tot_step,tot_step,
          ← ih,← ih,← ih,pow_add]
        have p := (ih (a::u) (b::v)).trans (rec_total a b u v n)
        rw [add_mul,mul_add,p,div_mul_eq_mul_div,mul_div_assoc']
        ring

end PeriodFactor.Harmonic
