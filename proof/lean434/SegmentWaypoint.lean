import PeriodFactor.Numbers

/-! # A two-segment detour around a finite alphabet

Choose an integer abscissa strictly to the right of the endpoints and
every pole. Each ray from an endpoint through a pole excludes at most
one height on that vertical line. A Gaussian integer above all those
heights gives a common waypoint, even when the two endpoints coincide.
-/
noncomputable section
namespace NumericalBridge.Segment
open Set
set_option maxHeartbeats 1200000

private def height (x : ℝ) (a z : ℂ) : ℝ :=
  a.im + (x - a.re) * (z.im - a.im) / (z.re - a.re)

private theorem hit_height {a c : ℂ} (h : a.re < c.re) {t : ℝ} (ht : 0 < t) :
    height c.re a (a + (t : ℂ) * (c-a)) = c.im := by
  simp only [height, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, add_sub_cancel_left,
    Complex.add_im, Complex.mul_im, Complex.sub_im, add_zero]
  have hd := sub_ne_zero.mpr h.ne'
  field_simp
  ring

theorem exists_waypoint {ι : Type} [Fintype ι] (p : ι ↪ ℂ) (a b : ℂ) :
    ∃ c : ℂ, IsAlgebraic ℚ c ∧ c ≠ a ∧ c ≠ b ∧ (∀ i, c ≠ p i) ∧
      (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, a + (t : ℂ) * (c - a) ≠ p i) ∧
      (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, c + (t : ℂ) * (b - c) ≠ p i) := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun i => (p i).re)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max a.re b.re) r)
  obtain ⟨hab,hp⟩ := max_lt_iff.mp hn
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hab
  let f (i : ι) := max (height n a (p i)) (height n b (p i))
  obtain ⟨s,hs⟩ := (Set.finite_range f).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt s
  let c : ℂ := n + (m:ℂ) * Complex.I
  have hc : IsAlgebraic ℚ c :=
    (isAlgebraic_natCast (R := ℚ) (A := ℂ) n).add
      ((isAlgebraic_natCast (R := ℚ) (A := ℂ) m).mul (by
        apply IsAlgebraic.of_pow (n := 4) (by decide)
        rw [Complex.I_pow_four]
        exact isAlgebraic_one))
  have xr : c.re = n := by simp [c]
  have yi : c.im = m := by simp [c]
  have h₁ : a.re < c.re := by rwa [xr]
  have h₂ : b.re < c.re := by rwa [xr]
  have above (i : ι) : height c.re a (p i) < c.im ∧ height c.re b (p i) < c.im := by
    rw [xr,yi]
    exact max_lt_iff.mp (lt_of_le_of_lt (hs (Set.mem_range_self i)) hm)
  refine ⟨c,hc,fun e => h₁.ne' (congrArg Complex.re e),fun e => h₂.ne' (congrArg Complex.re e),
    ?_,?_,?_⟩
  · intro i e
    have h : (p i).re < (n : ℝ) := lt_of_le_of_lt (hr (Set.mem_range_self i)) hp
    exact h.ne ((congrArg Complex.re e).symm.trans xr)
  · intro i t ht e
    apply (above i).1.ne
    rw [← e]
    exact hit_height h₁ ht.1
  · intro i t ht e
    apply (above i).2.ne
    rw [← e,show c + (t:ℂ) * (b-c) = b + ((1-t:ℝ):ℂ) * (c-b) by push_cast; ring]
    exact hit_height h₂ (sub_pos.mpr ht.2)

#print axioms exists_waypoint
end NumericalBridge.Segment
