import PeriodFactor.GraphAction
import PeriodFactor.OddShear
import PeriodFactor.OneScale
import PeriodFactor.MoveField
import PeriodFactor.OddLower

/-! # An exact unit displacement from two lifts of field automorphisms -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion Matrix OneScale
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
variable {H : Type*} [Group H] {Y : H → Matrix (Fin 3) (Fin 3) ℂ}

def OnRow (Y : H → Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (g : H) (l : Fin 3) :=
  Y g i l

def MovesEight (Y : H → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ σ : ℂ ≃ₐ[k] ℂ, σ (tau : ℂ) = (tau : ℂ) → ∃ g, Y g = blockEight.map σ

theorem shear_from_matrix (D : Covariant Y) (p : H) (a b c : ℂ)
    (h : D.A p = !![1,0,0; a,1,0; c,b,1]) :
    Shear (OnRow Y 0) (OnRow Y 1) (OnRow Y 2) p a b c := by
  constructor <;> intro g l <;>
    simp only [OnRow,D.law,h,Matrix.mul_apply] <;> rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  · change 1 * _ + (0 * _ + 0 * _) = _
    ring
  · change a * _ + (1 * _ + 0 * _) = _
    ring_nf; rfl
  · change c * _ + (b * _ + 1 * _) = _
    ring_nf; rfl

theorem unit_bracket (D : Covariant Y) (e : Y 1 = blockEight) (h : MovesEight Y)
    (h3 : Transcendental (Algebra.adjoin k {(tau : ℂ)}) (zetaThree : ℂ))
    (h5 : Transcendental (Algebra.adjoin k {(tau : ℂ), (zetaThree : ℂ)}) (zetaFive : ℂ)) :
    ∃ w, (∀ l, Y w 0 l = blockEight 0 l) ∧ (∀ l, Y w 1 l = blockEight 1 l) ∧
      Y w 2 0 = blockEight 2 0 + 1 := by
  obtain ⟨σ,hs,hσ⟩ := fixing_translate h3
  obtain ⟨η,ht,hη⟩ := fixing_translate h5
  have s := hs _ (Algebra.subset_adjoin (Set.mem_singleton _))
  have t := ht _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have t3 := ht _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨p,hp⟩ := h σ s
  obtain ⟨q,hq⟩ := h η t
  obtain ⟨c,hc⟩ := eight_shear σ s (D.A p) (by rw [← e,← D.law,mul_one,hp,e])
  obtain ⟨d,hd⟩ := eight_shear η t (D.A q) (by rw [← e,← D.law,mul_one,hq,e])
  obtain ⟨w,f,g,v⟩ := bracket (shear_from_matrix D p _ _ _ hc) (shear_from_matrix D q _ _ _ hd)
  simp only [OnRow,e] at f g v
  refine ⟨w,f,g,?_⟩
  have hv := v 0
  rw [hσ,hη,t3,sub_self,zero_div,mul_zero,sub_zero,add_sub_cancel_left,add_sub_cancel_left,
    show blockEight 0 0 = (tau : ℂ)^8 from rfl] at hv
  have hh : (1:ℂ)/(tau:ℂ)^3 * (1/(tau:ℂ)^5) * (tau:ℂ)^8 = 1 := by
    field_simp [tau_cne]
  rw [hh] at hv
  exact (sub_eq_iff_eq_add'.mp hv)

end PeriodFactor.Numbers
