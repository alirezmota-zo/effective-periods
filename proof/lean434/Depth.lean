import PeriodFactor.ConcreteEight
import PeriodFactor.HarmonicTable6
import PeriodFactor.HarmonicBasel

/-! # The rational columns of the degree (8,3,0) path quotient

The analytic path theory is external. This file checks the algebra
starting from single-letter shuffle and the two possible cut locations.
See Depth.md for the derivation of those input identities.
-/
noncomputable section
namespace NumericalBridge.Depth
open PeriodFactor.Numbers PeriodFactor.Harmonic Matrix
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def upper : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(tau:ℂ)^8, (tau:ℂ)^3 * (zetaFive:ℂ), (cornerEight:ℂ);
     0, (tau:ℂ)^3, (zetaThree:ℂ);
     0, 0, 1]

def plane := Submodule.span ℚ (Set.range (fun i => upper.col i))

theorem col (i : Fin 3) : upper.col i ∈ plane :=
  Submodule.subset_span ⟨i,rfl⟩

/-- A p q is the associator coefficient of the word x^p y x^q. -/
structure Single (A : ℕ → ℕ → ℂ) : Prop where
  axis (p : ℕ) (hp : 0 < p) : A p 0 = -(Z [p+1] : ℂ)
  shuffle (p q : ℕ) :
    ((p:ℂ)+1) * A (p+1) q + ((q:ℂ)+1) * A p (q+1) = 0

/-- Coefficient at x^4 y x^2 in A x^a A^(-1). -/
def gap (A : ℕ → ℕ → ℂ) (a : ℕ) :=
  (if a ≤ 2 then A 4 (2-a) else 0) - (if a ≤ 4 then A (4-a) 2 else 0)

variable {A : ℕ → ℕ → ℂ}

theorem gap_table (h : Single A) (a : ℕ) :
    gap A a =
      if a = 1 then -(tau:ℂ)^6 / 4032
      else if a = 2 then 5 * (zetaFive:ℂ)
      else if a = 3 then (tau:ℂ)^4 / 480
      else if a = 4 then (zetaThree:ℂ)
      else 0 := by
  have one (p : ℕ) : A p 1 = ((p:ℂ)+1) * (Z [p+2] : ℂ) := by
    have e := h.shuffle p 0
    rw [h.axis (p+1) (Nat.succ_pos p)] at e
    simp only [Nat.cast_zero,zero_add,one_mul,mul_neg,neg_add_eq_zero] at e
    exact e.symm
  have two (p : ℕ) : A p 2 = -(((p:ℂ)+1)*((p:ℂ)+2)/2) * (Z [p+3] : ℂ) := by
    have e := h.shuffle p 1
    rw [one (p+1)] at e
    push_cast at e
    linear_combination e/2
  by_cases ha : a ≤ 4
  · interval_cases a
    · simp [gap]
    · norm_num [gap,one,two,Table.value_z6,Z_basel]
      ring
    · have vf : (Z [5] : ℂ) = (zetaFive:ℂ) := rfl
      norm_num [gap,h.axis 4 (by decide),two,vf]
      ring
    · norm_num [gap,two,Table.value_z4,Z_basel]
      ring
    · norm_num [gap,two,Z_three]
  · simp only [gap,if_neg (by omega : ¬a ≤ 2), if_neg ha, sub_zero,
      if_neg (by omega : a ≠ 1), if_neg (by omega : a ≠ 2),
      if_neg (by omega : a ≠ 3), if_neg (by omega : a ≠ 4)]

def tail3 : List Bool := [false,false,true]

def projection (t a b c : ℂ) : Fin 3 → ℂ :=
  ![t*(-a/5),t*(-b),t*c]

theorem project_empty :
    projection 1 (zeta35:ℂ) (-(zetaThree:ℂ)) 1 = upper.col 2 := by
  funext i
  fin_cases i <;> simp [projection,upper,Matrix.col,cornerEight_val]

theorem low (h : Single A) (a : ℕ) :
    projection ((tau:ℂ)^(a+1)) (gap A a +
      (if a = 4 then -(zetaThree:ℂ) else 0)) (if a = 2 then 1 else 0) 0 ∈ plane := by
  rw [gap_table h]
  by_cases ha : a = 1
  · subst a
    convert plane.smul_mem (1/20160 : ℚ) (col 0) using 1
    funext j
    fin_cases j <;> norm_num [projection,upper,Matrix.col,Rat.smul_def]; ring
  by_cases hb : a = 2
  · subst a
    convert plane.neg_mem (col 1) using 1
    funext j
    fin_cases j <;> norm_num [projection,upper,Matrix.col]; ring
  by_cases hc : a = 3
  · subst a
    convert plane.smul_mem (-1/2400 : ℚ) (col 0) using 1
    funext j
    fin_cases j <;> norm_num [projection,upper,Matrix.col,Rat.smul_def]; ring
  convert plane.zero_mem using 1
  funext j
  by_cases hd : a = 4 <;> fin_cases j <;> simp [projection,ha,hb,hc,hd]

theorem high (a : ℕ) (v : List Bool) :
    projection ((tau:ℂ)^(a+1+v.length))
      (if a = 4 ∧ v = tail3 then 1 else 0) 0 0 ∈ plane := by
  by_cases hv : a = 4 ∧ v = tail3
  · obtain ⟨rfl,rfl⟩ := hv
    convert plane.smul_mem (-1/5 : ℚ) (col 0) using 1
    funext j
    fin_cases j <;> norm_num [projection,upper,Matrix.col,Rat.smul_def,tail3]; ring
  convert plane.zero_mem using 1
  funext j
  fin_cases j <;> simp [projection,hv]

/-- Input identities obtained by cutting an input after its first y. -/
structure Cuts (A : ℕ → ℕ → ℂ) (f : List Bool → Fin 3 → ℂ) : Prop where
  empty : f [] = projection 1 (zeta35:ℂ) (-(zetaThree:ℂ)) 1
  pure (a : ℕ) : f (List.replicate (a+1) false) = 0
  cut (a : ℕ) (v : List Bool) :
    f (List.replicate a false ++ true :: v) =
      projection ((tau:ℂ)^(a+1+v.length))
        ((if a = 4 then (if v = [] then -(zetaThree:ℂ)
          else if v = tail3 then 1 else 0) else 0) + (if v = [] then gap A a else 0))
        (if a = 2 ∧ v = [] then 1 else 0) 0

theorem decompose (l : List Bool) :
    (∃ a, l = List.replicate a false) ∨
    ∃ a v, l = List.replicate a false ++ true :: v := by
  induction l with
  | nil => exact .inl ⟨0,rfl⟩
  | cons b l ih =>
    cases b
    · rcases ih with ⟨a,rfl⟩ | ⟨a,v,rfl⟩
      · exact .inl ⟨a+1,by simp [List.replicate_succ]⟩
      · exact .inr ⟨a+1,v,by simp [List.replicate_succ]⟩
    · exact .inr ⟨0,l,rfl⟩

theorem span_all {f : List Bool → Fin 3 → ℂ} (h : Single A) (hc : Cuts A f) (l : List Bool) :
    f l ∈ plane := by
  rcases decompose l with ⟨_ | a,rfl⟩ | ⟨a,v,rfl⟩
  · rw [List.replicate_zero,hc.empty,project_empty]
    exact col 2
  · rw [hc.pure]
    exact plane.zero_mem
  rw [hc.cut]
  by_cases hv : v = []
  · subst v
    simpa only [List.length_nil,Nat.add_zero,Nat.zero_add,if_true,and_true,add_comm] using low h a
  · convert high a v using 1
    simp only [hv,if_false,and_false,add_zero]
    by_cases ha : a = 4 <;> simp [ha]
end NumericalBridge.Depth
#check NumericalBridge.Depth.span_all
#print axioms NumericalBridge.Depth.span_all
