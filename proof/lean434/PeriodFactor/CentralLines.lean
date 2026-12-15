import PeriodFactor.LocalEight

/-!
# The central orbit of the numerical block

Apply the shear calculation at an arbitrary translate of the base.
Iteration leaves the four lower-weight entries unchanged and translates
the corner by an arbitrary natural multiple of the same nonzero number.
-/

noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion OneScale ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

namespace LocalEight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (Matrix ι ι ℂ)ˣ}

private theorem central_at {e : Fin 3 → ι} {B : Matrix ι ι ℂ} (hb : IsUnit B)
    (p q : G) (hq : (q.val : Matrix ι ι ℂ) = (p.val : Matrix ι ι ℂ).map conj)
    (h : rows e ((p.val : Matrix ι ι ℂ)*B) = leftEight 2 * rows e B) (g : G) :
    ∃ w : G, (∀ l, act B (e 0) w l = act B (e 0) g l) ∧
      (∀ l, act B (e 1) w l = act B (e 1) g l) ∧
      ∀ l, act B (e 2) w l - act B (e 2) g l =
        5208 * (ratio zetaThree 3 - conj (ratio zetaThree 3)) *
          (ratio zetaFive 5 - conj (ratio zetaFive 5)) * act B (e 0) g l := by
  let D := (g.val : Matrix ι ι ℂ) * B
  have U := scale (e := e) (p := p) D (leftEight 2) (ratio zetaThree 3) (ratio zetaFive 5)
    (cancel_right hb h) (by norm_num [leftEight]) (by simp [leftEight]) (by simp [leftEight])
    (by norm_num [leftEight]) (by norm_num [leftEight]) (by simp [leftEight])
    (by norm_num [leftEight]) (by simp [leftEight])
  have V := scale (e := e) (p := q) D ((leftEight 2).map conj)
    (conj (ratio zetaThree 3)) (conj (ratio zetaFive 5))
    (conjugate hq (cancel_right hb h)) (by norm_num [leftEight,map_ofNat]) (by simp [leftEight])
    (by simp [leftEight]) (by norm_num [leftEight,map_ofNat]) (by norm_num [leftEight,map_ofNat])
    (by simp [leftEight]) (by change conj (((2:ℂ)^5-1)*ratio zetaFive 5) = _; rw [map_mul,map_sub,map_pow,map_ofNat,map_one]; norm_num) (by simp [leftEight])
  obtain ⟨w,h₁,h₂,h₃⟩ := central U V
  simp only [act_one] at h₁ h₂ h₃
  have he (i l : ι) : act B i (w*g) l = act D i w l := by
    change (((w.val : Matrix ι ι ℂ) * (g.val : Matrix ι ι ℂ)) * B) i l = _
    rw [Matrix.mul_assoc]
    rfl
  refine ⟨w*g,?_⟩
  simp only [he]
  exact ⟨h₁,h₂,h₃⟩

end LocalEight

open LocalEight

theorem EightBlock.central_lines (F : EightBlock) :
    ∃ w : ℕ → F.G, (∀ n, act F.B (F.e 0) (w n) (F.e 0) = F.B (F.e 0) (F.e 0)) ∧
      (∀ n, act F.B (F.e 1) (w n) (F.e 1) = F.B (F.e 1) (F.e 1)) ∧
      (∀ n, act F.B (F.e 1) (w n) (F.e 0) = F.B (F.e 1) (F.e 0)) ∧
      (∀ n, act F.B (F.e 2) (w n) (F.e 1) = F.B (F.e 2) (F.e 1)) ∧
      Function.Injective (fun n => act F.B (F.e 2) (w n) (F.e 0)) := by
  have he (a b : Fin 3) : F.B (F.e a) (F.e b) = blockEight a b :=
    congrArg (fun L : Matrix (Fin 3) (Fin 3) ℂ => L a b) F.block
  have ht : F.B (F.e 0) (F.e 0) = (tau:ℂ)^8 := he 0 0
  have hz : F.B (F.e 0) (F.e 1) = 0 := he 0 1
  let d := 20832 * (zetaThree:ℂ) * (zetaFive:ℂ)
  have line (n : ℕ) : ∃ g : F.G, (∀ l, act F.B (F.e 0) g l = F.B (F.e 0) l) ∧
      (∀ l, act F.B (F.e 1) g l = F.B (F.e 1) l) ∧
      act F.B (F.e 2) g (F.e 1) = F.B (F.e 2) (F.e 1) ∧
      act F.B (F.e 2) g (F.e 0) = F.B (F.e 2) (F.e 0) + n*d := by
    induction n with
    | zero => exact ⟨1,by simp [act_one]⟩
    | succ n ih =>
      obtain ⟨g,u,v,a,b⟩ := ih
      obtain ⟨w,r,s,t⟩ := central_at (e := F.e) F.O.unit F.p F.q F.bar F.hodge g
      refine ⟨w,fun l => (r l).trans (u l),fun l => (s l).trans (v l),?_,?_⟩
      · have h := t (F.e 1)
        rw [u,hz,mul_zero,sub_eq_zero] at h
        exact h.trans a
      · have h := t (F.e 0)
        rw [u,ht,single_displacement,b] at h
        rw [sub_eq_iff_eq_add'.mp h,Nat.cast_succ,add_mul,one_mul,← add_assoc]
  choose w h₁ h₂ h₃ h₄ using line
  refine ⟨w,fun n => h₁ n _,fun n => h₂ n _,fun n => h₂ n _,h₃,?_⟩
  intro n m h
  dsimp only at h
  rw [h₄,h₄] at h
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ single_displacement_ne (add_left_cancel h))

end PeriodFactor.Numbers
