import PeriodFactor.Zeta

/-!
# Depth-two numerical zeta periods

Take a cube with two blocks of a and b coordinates and let X and Y be their
respective products. The rational integrand is Y / ((1 - X Y)(1 - Y)).
All series are shown summable and all denominators nonzero on the open cube.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial

/-- Increasing index convention. The extra zero index contributes zero. -/
def doubleZeta (a b : ℕ) : ℝ :=
  ∑' r : ℕ, ∑' s : ℕ, if r < s then 1 / ((r : ℝ)^a * (s : ℝ)^b) else 0

namespace Double
variable (a b : ℕ)

def term (p : ℕ × ℕ) : ℝ :=
  1 / (((p.1 : ℝ) + 1) ^ a) * (1 / (((p.1 : ℝ) + p.2 + 1 + 1) ^ b))

variable {a b}

theorem term_sum (ha : 1 < a) (hb : 1 < b) : Summable (term a b) := by
  have hs := (Real.summable_one_div_nat_pow.mpr ha).mul_of_nonneg
      (Real.summable_one_div_nat_pow.mpr hb)
      (fun i ↦ by dsimp; positivity) (fun i ↦ by dsimp; positivity)
  let g : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1, p.1 + p.2 + 1 + 1)
  have hg : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    simp [g] at h ⊢
    omega
  simpa only [g, Function.comp_def, Nat.cast_add, Nat.cast_one, term] using! hs.comp_injective hg

theorem series (ha : 1 < a) (hb : 1 < b) :
    doubleZeta a b = ∑' p, term a b p := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    if p.1 < p.2 then 1 / ((p.1 : ℝ)^a * (p.2 : ℝ)^b) else 0
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le _ _
      ((Real.summable_one_div_nat_pow.mpr ha).mul_of_nonneg
        (Real.summable_one_div_nat_pow.mpr hb)
        (fun i ↦ by dsimp; positivity) (fun i ↦ by dsimp; positivity))
    · intro p
      unfold f
      split <;> positivity
    · intro p
      simp only [f, one_div_mul_one_div]
      split
      · exact le_rfl
      · positivity
  let g : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1, p.1 + p.2 + 1 + 1)
  have hg : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    simp [g] at h ⊢
    omega
  have hr : Function.support f ⊆ Set.range g := by
    rintro ⟨r,s⟩ h
    change (if r < s then 1 / ((r : ℝ)^a * (s : ℝ)^b) else 0) ≠ 0 at h
    have hr : r ≠ 0 := by
      rintro rfl
      simp [zero_pow (show a ≠ 0 by omega)] at h
    have hrs : r < s := by
      by_contra hn
      exact h (if_neg hn)
    exact ⟨(r - 1, s - r - 1), by simp [g]; omega⟩
  calc
    doubleZeta a b = ∑' p, f p := hf.tsum_prod.symm
    _ = ∑' p, f (g p) := (hg.tsum_eq hr).symm
    _ = ∑' p, term a b p := by
      apply tsum_congr
      rintro ⟨r,s⟩
      simp only [f,g, if_pos (show r + 1 < r + s + 1 + 1 by omega), Nat.cast_add,
        Nat.cast_one, term, one_div_mul_one_div]

variable (a b)

def leftBlock (x : Fin (a + b) → ℝ) : ℝ := ∏ i : Fin a, x (Fin.castAdd b i)
def rightBlock (x : Fin (a + b) → ℝ) : ℝ := ∏ i : Fin b, x (Fin.natAdd a i)

def kernel (x : Fin (a+b) → ℝ) : ℝ :=
  rightBlock a b x / ((1 - leftBlock a b x * rightBlock a b x) * (1 - rightBlock a b x))

def monomial (p : ℕ × ℕ) (x : Fin (a+b) → ℝ) : ℝ :=
  leftBlock a b x ^ p.1 * rightBlock a b x ^ (p.1 + p.2 + 1)

theorem moment (p : ℕ × ℕ) : IntegrableOn (monomial a b p) (cube (a + b)) ∧
    (∫ x in cube (a+b), monomial a b p x) = term a b p := by
  let d := Fin.append (fun _ : Fin a ↦ p.1) (fun _ : Fin b ↦ p.1 + p.2 + 1)
  have hmono : monomial a b p = fun x ↦ ∏ i : Fin (a+b), x i ^ d i := by
    funext x
    rw [Fin.prod_univ_add]
    simp only [d, Fin.append_left, Fin.append_right, Finset.prod_pow]
    rfl
  have hr : (volume : Measure (Fin (a + b) → ℝ)).restrict (cube (a + b)) =
      Measure.pi (fun _ : Fin (a + b) ↦ volume.restrict (Ioo (0 : ℝ) 1)) :=
    Measure.restrict_pi_pi (fun _ : Fin (a + b) ↦ volume) (fun _ ↦ Ioo 0 1)
  simp only [IntegrableOn, hr, hmono]
  constructor
  · apply Integrable.fintype_prod (f := fun i ↦ fun y : ℝ ↦ y ^ d i)
    intro i
    exact ((continuous_id.pow (d i)).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · rw [integral_fintype_prod_eq_prod (E := fun _ : Fin (a+b) ↦ ℝ)
      (fun i ↦ fun y : ℝ ↦ y ^ d i), Fin.prod_univ_add]
    simp only [d, Fin.append_left, Fin.append_right, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp [term]

variable {a b}

private theorem block_bound {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) : 0 ≤ ∏ i, x i ∧ (∏ i, x i) < 1 := by
  refine ⟨Finset.prod_nonneg (fun i _ ↦ (hx i).1.le), ?_⟩
  simpa using Finset.prod_lt_prod_of_nonempty₀ (f := x) (g := fun _ ↦ 1)
    (s := Finset.univ) (fun i _ ↦ (hx i).1) (fun i _ ↦ (hx i).2)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem controls (ha : 1 < a) (hb : 1 < b) {x : Fin (a+b) → ℝ} (hx : x ∈ cube (a+b)) :
    0 ≤ leftBlock a b x ∧ 0 ≤ rightBlock a b x ∧
    leftBlock a b x * rightBlock a b x < 1 ∧ rightBlock a b x < 1 := by
  have h : ∀ i, x i ∈ Ioo 0 1 := Set.mem_univ_pi.mp hx
  have h₁ : 0 ≤ leftBlock a b x :=
    (block_bound (n := a) (by omega) (fun i ↦ x (Fin.castAdd b i)) (fun i ↦ h _)).1
  have h₂ := block_bound (n := b) (by omega) (fun i ↦ x (Fin.natAdd a i)) (fun i ↦ h _)
  refine ⟨h₁, h₂.1, ?_, h₂.2⟩
  have h₃ := (block_bound (by omega) x h).2
  rw [Fin.prod_univ_add] at h₃
  exact h₃

theorem expand (ha : 1 < a) (hb : 1 < b) {x : Fin (a+b) → ℝ} (hx : x ∈ cube (a+b)) :
    kernel a b x = ∑' p, monomial a b p x := by
  obtain ⟨hl,hr,hlr,hr'⟩ := controls ha hb hx
  have h₁ := summable_geometric_of_lt_one (mul_nonneg hl hr) hlr
  have h₂ := summable_geometric_of_lt_one hr hr'
  unfold kernel
  rw [div_eq_mul_inv, mul_inv, ← tsum_geometric_of_lt_one (mul_nonneg hl hr) hlr,
    ← tsum_geometric_of_lt_one hr hr', tsum_mul_tsum_of_summable_norm h₁.norm h₂.norm,
    ← tsum_mul_left]
  apply tsum_congr
  intro p
  simp only [monomial, mul_pow, pow_succ, pow_add]
  ring

theorem integral (ha : 1 < a) (hb : 1 < b) :
    (∫ x in cube (a+b), kernel a b x) = doubleZeta a b := by
  have hm : MeasurableSet (cube (a+b)) := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioo)
  have hi : ∀ p, Integrable (monomial a b p) (volume.restrict (cube (a+b))) :=
    fun p ↦ (moment a b p).1
  have hs : Summable (fun p ↦ ∫ x in cube (a+b), ‖monomial a b p x‖) := by
    apply (term_sum ha hb).congr
    intro p
    rw [← (moment a b p).2]
    apply setIntegral_congr_fun hm
    intro x hx
    obtain ⟨hl, hr, _⟩ := controls ha hb hx
    exact (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hl _) (pow_nonneg hr _))).symm
  rw [series ha hb]
  calc
    _ = ∫ x in cube (a+b), ∑' p, monomial a b p x :=
        setIntegral_congr_fun hm fun _ hx ↦ expand ha hb hx
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hi hs]
      exact tsum_congr fun p ↦ (moment a b p).2

end Double

open Double

theorem doubleZeta_pos {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    0 < doubleZeta a b := by
  rw [series ha hb]
  exact (term_sum ha hb).tsum_pos (fun p ↦ by unfold term; positivity)
    (0, 0) (by unfold term; positivity)

theorem doubleZeta_mem {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    (doubleZeta a b : ℂ) ∈ P := by
  have hi : IntegrableOn (kernel a b) (cube (a + b)) := by
    by_contra h
    exact (doubleZeta_pos ha hb).ne' ((Double.integral ha hb).symm.trans (integral_undef h))
  let u : MvPolynomial (Fin (a + b)) ℚ := ∏ i : Fin a, X (Fin.castAdd b i)
  let v : MvPolynomial (Fin (a + b)) ℚ := ∏ i : Fin b, X (Fin.natAdd a i)
  let q := (1 - u * v) * (1 - v)
  have hq : ∀ x ∈ cube (a+b), aeval x q ≠ (0 : ℝ) := by
    intro x hx
    obtain ⟨_,_,hxy,hy⟩ := controls ha hb hx
    simp only [q,u,v,map_sub,map_one,map_mul,map_prod,aeval_X]
    exact (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hy)).ne'
  rw [← Double.integral ha hb]
  simpa only [q,u,v,map_sub,map_one,map_mul,map_prod,aeval_X,kernel,leftBlock,rightBlock] using!
    integral_mem (semi_cube (a+b)) v q hq (by
      simpa only [q,u,v,map_sub,map_one,map_mul,map_prod,aeval_X,kernel,leftBlock,rightBlock] using! hi)

def zeta35 : P := ⟨_, doubleZeta_mem (a := 3) (b := 5) (by decide) (by decide)⟩

end PeriodFactor.Numbers
