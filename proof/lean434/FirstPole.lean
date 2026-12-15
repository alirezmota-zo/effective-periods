import PeriodFactor.Endpoint
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! Absolute convergence forces the first and last letters to avoid the
corresponding endpoints. Fubini supplies an integrable slice on a simplex
of positive volume in the remaining coordinates. -/

noncomputable section
namespace PeriodFactor.Numbers
open MeasureTheory Set
variable {n : ℕ}

private theorem simplex_cons {y : Fin n → ℝ} {a t c b : ℝ}
    (ht : t ∈ Ioo a c) (hc : c < b) (hy : y ∈ simplex n c b) :
    Fin.cons t y ∈ simplex (n+1) a b := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨ht.1,ht.2.trans hc⟩
    | succ i =>
      rw [Fin.cons_succ]
      exact ⟨ht.1.trans (ht.2.trans (hy.1 i).1),(hy.1 i).2⟩
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact False.elim (not_lt.mpr (Fin.zero_le _) hij)
    | succ j =>
      rw [Fin.cons_succ]
      cases i using Fin.cases with
      | zero => exact ht.2.trans (hy.1 j).1
      | succ i =>
        rw [Fin.cons_succ]
        exact hy.2 (Fin.succ_lt_succ_iff.mp hij)

private theorem simplex_nonempty {a b : ℝ} (h : a < b) :
    (simplex n a b).Nonempty := by
  induction n generalizing a with
  | zero =>
    exact ⟨fun _ => 0,fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨c,hac,hcb⟩ := exists_between h
    obtain ⟨t,hat,htc⟩ := exists_between hac
    obtain ⟨y,hy⟩ := ih hcb
    exact ⟨_,simplex_cons ⟨hat,htc⟩ hcb hy⟩

private theorem simplex_open (a b : ℝ) : IsOpen (simplex n a b) := by
  change IsOpen {x : Fin n → ℝ | (∀ i, x i ∈ Ioo a b) ∧ (∀ i j, i < j → x i < x j)}
  rw [setOf_and,setOf_forall,setOf_forall]
  refine (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)).inter ?_
  apply isOpen_iInter_of_finite
  intro i
  rw [setOf_forall]
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i < j
  · simp only [h,true_implies]
    exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · simp [h]

private theorem pole_slice {w : Fin (n+1) → ℂ}
    (hn : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, (t : ℂ) ≠ w i)
    (hi : IntegrableOn (segmentKernel 0 1 w) (simplex (n+1) 0 1))
    (i : Fin (n+1)) {a b c d p : ℝ} (hab : a < b) (hcd : c < d)
    (hp : p ∈ Icc a b)
    (hbox : ∀ y ∈ simplex n c d, ∀ t ∈ Ioo a b,
      @Fin.insertNth n (fun _ => ℝ) i t y ∈ simplex (n+1) 0 1) :
    w i ≠ (p : ℂ) := by
  intro he
  let f := (simplex (n+1) 0 1).indicator (segmentKernel 0 1 w)
  have hf : Integrable f := (integrable_indicator_iff (Vertical.measurable_simplex _ _)).mpr hi
  have hprod : Integrable (fun z : ℝ × (Fin n → ℝ) =>
      f (@Fin.insertNth n (fun _ => ℝ) i z.1 z.2)) (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm.integrable_comp_of_integrable hf
  have hpos : volume (simplex n c d) ≠ 0 :=
    (IsOpen.measure_pos volume (simplex_open c d) (simplex_nonempty hcd)).ne'
  obtain ⟨y,hy,hfy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae hprod.prod_left_ae)
  let C := ∏ j, ((y j : ℂ) - w (i.succAbove j))⁻¹
  have hC : C ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply inv_ne_zero
    apply sub_ne_zero.mpr
    apply hn
    obtain ⟨t,hat,htb⟩ := exists_between hab
    have hj := (hbox y hy t ⟨hat,htb⟩).1 (i.succAbove j)
    rwa [Fin.insertNth_apply_succAbove] at hj
  have hs : IntegrableOn (fun t : ℝ => (((t-p)⁻¹ : ℝ) : ℂ)) (Ioo a b) := by
    refine (hfy.mul_const C⁻¹).integrableOn.congr_fun ?_ measurableSet_Ioo
    intro t ht
    change f (@Fin.insertNth n (fun _ => ℝ) i t y) * C⁻¹ = _
    rw [show f = (simplex (n+1) 0 1).indicator (segmentKernel 0 1 w) from rfl,
      indicator_of_mem (hbox y hy t ht),segmentKernel,Fin.prod_univ_succAbove _ i]
    simp only [sub_zero,zero_add,mul_one,one_div,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove,he,Complex.ofReal_inv,Complex.ofReal_sub]
    exact mul_inv_cancel_right₀ hC _
  have hr : IntegrableOn (fun t : ℝ => (t-p)⁻¹) (Ioo a b) := Integrable.re hs
  have h := intervalIntegrable_sub_inv_iff.mp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hr)
  exact h.elim hab.ne (fun h' => h' (by rwa [uIcc_of_le hab.le]))

theorem first_pole_ne {w : Fin (n+1) → ℂ}
    (hn : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, (t : ℂ) ≠ w i)
    (hi : IntegrableOn (segmentKernel 0 1 w) (simplex (n+1) 0 1)) : w 0 ≠ 0 := by
  rw [← Complex.ofReal_zero]
  refine pole_slice hn hi 0 (a := 0) (b := 1/2) (c := 1/2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro y hy t ht
  rw [Fin.insertNth_zero']
  exact simplex_cons ht (by norm_num) hy

end PeriodFactor.Numbers
