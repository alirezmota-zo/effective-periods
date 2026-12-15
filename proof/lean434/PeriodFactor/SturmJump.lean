module

public import PeriodFactor.SturmLocal
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# The jump across one isolated simple root

The recursive score is constant on each side of the root. A shared
factor cancels at both endpoints. Otherwise the first sign changes,
while the remainder of the recursive score is locally constant even
at the root itself.
-/

noncomputable section
namespace PeriodFactor.Numbers.Sturm
open Polynomial Filter Set
open scoped Topology

theorem score_const {m : ℕ} {f g : ℝ[X]} {s : Set ℝ} (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, f.eval t ≠ 0) (hm : g.natDegree + 2 ≤ m)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : score m f g x = score m f g y := by
  letI : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hc : IsLocallyConstant (fun z : s => score m f g z) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    exact (continuous_subtype_val.tendsto z).eventually
      (local_score m f g (hf z z.property) hm)
  exact hc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

theorem jump {a b r : ℝ} {f g : ℝ[X]} {m : ℕ} (ha : a < r) (hb : r < b)
    (hf : ∀ t ∈ Set.Icc a b, f.eval t ≠ 0) (hm : g.natDegree + 4 ≤ m) :
    score m ((X-C r)*f) g b - score m ((X-C r)*f) g a =
      2 * Real.sign (f.eval r * g.eval r) := by
  by_cases hg : g.eval r = 0
  · obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr hg : X - C r ∣ g)
    have hdeg : q.natDegree + 2 ≤ m := by
      rw [hq] at hm
      by_cases hz : q = 0
      · rw [hz,natDegree_zero]
        omega
      rw [natDegree_mul (X_sub_C_ne_zero _) hz] at hm
      omega
    have h1 : (X - C r).eval a ≠ 0 := by
      rw [eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr ha.ne
    have h2 : (X - C r).eval b ≠ 0 := by
      rw [eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr hb.ne'
    have hab := (ha.trans hb).le
    have he := score_const isPreconnected_Icc hf hdeg
      (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
    rw [hg,mul_zero,Real.sign_zero,mul_zero,hq,mul_score _ _ _ _ h2,
      mul_score _ _ _ _ h1,he,sub_self]
  cases m with
  | zero => omega
  | succ m =>
    let p := (X - C r) * f
    have hz : g ≠ 0 := fun h => hg (by rw [h,eval_zero])
    have hdeg : (p % g).natDegree ≤ g.natDegree :=
      natDegree_le_natDegree (degree_mod_lt p hz).le
    have ht := local_score m g (p % g) hg (by omega)
    have hs := sign_local (f * g) (x := r)
      (by rw [eval_mul]; exact mul_ne_zero (hf r ⟨ha.le,hb.le⟩) hg)
    simp only [eval_mul] at hs
    have hn : ∀ᶠ t in 𝓝 r, score (m+1) p g t =
        Real.sign (t-r) * Real.sign (f.eval r * g.eval r) - score m g (p % g) r := by
      filter_upwards [ht,hs] with t htt hst
      rw [score,htt,show p.eval t = (t-r) * f.eval t by simp [p],
        mul_assoc,sign_mul,hst]
    obtain ⟨l,u,⟨hl,hu⟩,hh⟩ := hn.exists_Ioo_subset
    obtain ⟨x,hax,hxr⟩ := exists_between (max_lt ha hl)
    obtain ⟨y,hry,hyb⟩ := exists_between (lt_min hb hu)
    obtain ⟨hax,hlx⟩ := max_lt_iff.mp hax
    obtain ⟨hyb,hyu⟩ := lt_min_iff.mp hyb
    have hx := hh (show x ∈ Ioo l u from ⟨hlx,hxr.trans hu⟩)
    have hy := hh (show y ∈ Ioo l u from ⟨hl.trans hry,hyu⟩)
    simp only [mem_setOf_eq] at hx hy
    have hleft : ∀ t ∈ Ico a r, p.eval t ≠ 0 := by
      intro t ht
      simp only [p,eval_mul,eval_sub,eval_X,eval_C]
      exact mul_ne_zero (sub_ne_zero.mpr ht.2.ne) (hf t ⟨ht.1,(ht.2.trans hb).le⟩)
    have hright : ∀ t ∈ Ioc r b, p.eval t ≠ 0 := by
      intro t ht
      simp only [p,eval_mul,eval_sub,eval_X,eval_C]
      exact mul_ne_zero (sub_ne_zero.mpr ht.1.ne') (hf t ⟨(ha.trans ht.1).le,ht.2⟩)
    have hm' : g.natDegree + 2 ≤ m + 1 := by omega
    have hL := score_const isPreconnected_Ico hleft hm'
      (show a ∈ Ico a r from ⟨le_rfl,ha⟩) (show x ∈ Ico a r from ⟨hax.le,hxr⟩)
    have hR := score_const isPreconnected_Ioc hright hm'
      (show b ∈ Ioc r b from ⟨hb,le_rfl⟩) (show y ∈ Ioc r b from ⟨hry,hyb.le⟩)
    change score (m+1) p g b - score (m+1) p g a = _
    rw [hL,hR,hx,hy,Real.sign_of_neg (sub_neg.mpr hxr),Real.sign_of_pos (sub_pos.mpr hry)]
    ring

end PeriodFactor.Numbers.Sturm

