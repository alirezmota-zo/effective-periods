import PeriodFactor.HarmonicWeight
import PeriodFactor.HarmonicPassage
import PeriodFactor.HarmonicStuffle
import PeriodFactor.HarmonicLimit
import PeriodFactor.HarmonicGaps
import PeriodFactor.HarmonicShuffle

/-! Finite shuffle identities pass to numerical multiple zeta values. -/
noncomputable section
namespace PeriodFactor.Harmonic
open Filter Topology

theorem pass_list {l : List (List ℕ)} (hl : l.all good = true) :
    Tendsto (terms l) atTop (𝓝 (total l)) :=
  tendsto_terms (fun w hw => summable_A (good_adm (List.all_eq_true.mp hl w hw)))

theorem stuff_numeric {u v : List ℕ} {l : List (List ℕ)}
    (hu : good u = true) (hv : good v = true) (e : stuff u v = l)
    (hl : l.all good = true) : total l = Z u * Z v := by
  apply tendsto_nhds_unique (pass_list hl)
  have h := (H_tendsto (summable_A (good_adm hu))).mul (H_tendsto (summable_A (good_adm hv)))
  exact h.congr' (Eventually.of_forall (fun n => by rw [terms, ← e]; exact stuff_H u v n))

theorem shuf_numeric {u v : List ℕ} {l : List (List ℕ)}
    (hu : good u = true) (hv : good v = true) (e : shuf u v = l)
    (hl : l.all good = true) : total l = Z u * Z v := by
  apply tendsto_nhds_unique (pass_list hl)
  have h := tri_tendsto (summable_A (good_adm hu)) (summable_A (good_adm hv))
  exact h.congr' (Eventually.of_forall (fun n => by
    rw [terms, ← e]; exact tri_shuffle u v (good_adm hu).1 (good_adm hv).1 n))

/-- Both expansions contain exactly the same leading term. It is cancelled
at each finite cutoff, before taking the limit. -/
theorem reg_numeric {a : ℕ} {w : List ℕ} {s t : List (List ℕ)}
    (h : good (a::w) = true)
    (e : shuf [1] (a::w) = (1::a::w)::s) (d : stuff [1] (a::w) = (1::a::w)::t)
    (hs : s.all good = true) (ht : t.all good = true) :
    total s = total t := by
  have hb := tri_boundary (weighted_adm (good_adm h) (by simp))
  have eq (N : ℕ) : H (a::w) N * H [1] N - tri (a::w) [1] N = terms t N - terms s N := by
    rw [mul_comm,stuff_H,tri_flip,tri_shuffle _ _ (by simp) (good_adm h).1,d,e]
    simp only [List.map_cons,List.sum_cons,terms]
    ring
  have hd : Tendsto (fun N => terms t N - terms s N) atTop (𝓝 0) :=
    hb.congr' (Eventually.of_forall eq)
  exact (sub_eq_zero.mp (tendsto_nhds_unique ((pass_list ht).sub (pass_list hs)) hd)).symm

end PeriodFactor.Harmonic
