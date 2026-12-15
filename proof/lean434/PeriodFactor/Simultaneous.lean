import PeriodFactor.WeightFrame

/-!
# Simultaneous detection on a single orbit curve

Avoid the vertex values of the varying polynomials on one principal
open. A polynomial with a scalar value has this same value at every
ground-field point, so it requires no additional avoidance condition.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion.WeightFrame
open MvPolynomial

theorem simultaneous {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k]
    (F : WeightFrame k K) (s : Finset (MvPolynomial (F.ix × F.ix) k)) :
    ∃ g : F.G, ∀ p ∈ s, (aeval (flat F.B) p ≠ 0 → aeval (F.curve g) p ≠ 0) ∧
      (Varies (flat F.B) p → 0 < (aeval (F.curve g) p).natDegree) := by
  classical
  let z := flat (matAt F.W 0 * F.B)
  let ps := (s.filter (Varies (flat F.B))).toList
  have mem (p) : p ∈ ps ↔ p ∈ s ∧ Varies (flat F.B) p := by
    simp only [ps,Finset.mem_toList,Finset.mem_filter]
  obtain ⟨U,hU,eU⟩ := avoid_list (b := flat F.B) z ps
    (fun p hp => ((mem p).mp hp).2)
  have hd : aeval (flat F.B) (detPoly F.ix k) ≠ 0 := by
    rw [eval_det]
    exact (F.B.isUnit_iff_isUnit_det.mp F.orbit.unit).ne_zero
  obtain ⟨q,hq,hn⟩ := exists_point (b := flat F.B) (detPoly F.ix k * U)
    (by rw [map_mul]; exact mul_ne_zero hd hU)
  rw [map_mul] at hn
  have hu : IsUnit (restore q) := by
    rw [Matrix.isUnit_iff_isUnit_det,← eval_det (k := k),isUnit_iff_ne_zero]
    exact left_ne_zero_of_mul hn
  obtain ⟨g,hg,he⟩ := F.orbit.lift (restore q) hq hu
  let u : F.G := ⟨g,hg⟩
  have h0 (i) : (F.curve u i).eval 0 = z i := by
    change flat (matAt (pathMatrix (g : Matrix F.ix F.ix K) F.W F.B) 0) i = _
    rw [matAt_path,F.total.fixed g hg]
  have h1 (i) : (F.curve u i).eval 1 = algebraMap k K (q i) := by
    change flat (matAt (pathMatrix (g : Matrix F.ix F.ix K) F.W F.B) 1) i = _
    rw [matAt_path,F.total.one,mul_one,he]
    rfl
  refine ⟨u,fun p hp => ?_⟩
  have ev : (aeval (F.curve u) p).eval 1 = algebraMap k K (aeval q p) := by
    simp only [eval_path,h1]
    change _ = (Algebra.ofId k K) (aeval q p)
    rw [comp_aeval_apply]
    rfl
  have pos (hv : Varies (flat F.B) p) : 0 < (aeval (F.curve u) p).natDegree := by
    have ne : (aeval (F.curve u) p).eval 1 ≠ (aeval (F.curve u) p).eval 0 := by
      rw [ev,eval_path]
      simp only [h0]
      exact eU q (right_ne_zero_of_mul hn) p ((mem p).mpr ⟨hp,hv⟩)
    by_contra! h
    apply ne
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)]
    simp
  refine ⟨?_,pos⟩
  intro nz hz
  by_cases hv : Varies (flat F.B) p
  · simpa [hz] using pos hv
  · unfold Varies at hv
    push Not at hv
    obtain ⟨c,hc⟩ := hv
    have eq := hq (p - C c) (by rw [map_sub,aeval_C,hc,sub_self])
    rw [map_sub,aeval_C,Algebra.algebraMap_self_apply,sub_eq_zero] at eq
    rw [hz,Polynomial.eval_zero,eq,← hc] at ev
    exact nz ev.symm

end PeriodFactor.FiniteMotion.WeightFrame
