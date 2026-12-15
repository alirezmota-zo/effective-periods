import PeriodFactor.LocalEight

/-!
# Two independent infinite families from one scale

A shear and its rescaling have directions (a,b) and (8a,32b).
Dividing out the eighth power of the former yields a pure second
direction, even when the corner entry of each shear is unknown.
-/
noncomputable section
namespace PeriodFactor.OneScale
variable {H ι : Type*} [Group H] {T X Z : H → ι → ℂ}
    {w v : H} {a b c d : ℂ}

theorem Shear.iterate (P : Shear T X Z w a b c) (n : ℕ) :
    ∃ e, Shear T X Z (w^n) (n*a) (n*b) e := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    constructor <;> simp
  | succ n ih =>
    obtain ⟨e,S⟩ := ih
    rw [pow_succ']
    refine ⟨e + b*(n*a) + c,?_⟩
    constructor <;> intro g l <;> rw [mul_assoc]
    · rw [P.t,S.t]
    · rw [P.x,S.x,S.t,Nat.cast_succ]; ring
    · rw [P.z,S.z,S.x,S.t,Nat.cast_succ]; ring

theorem Shear.isolate (P : Shear T X Z w a b c) (Q : Shear T X Z v (8*a) (32*b) d) :
    ∃ e, Shear T X Z ((w^8)⁻¹*v) 0 (24*b) e := by
  obtain ⟨e,W⟩ := P.iterate 8
  norm_num only [Nat.cast_ofNat] at W
  let f := (w^8)⁻¹*v
  have eq (g : H) : w^8*(f*g) = v*g := by rw [← mul_assoc,show w^8*f = v from mul_inv_cancel_left _ _]
  have ht (g : H) (l : ι) : T (f*g) l = T g l := by rw [← W.t,eq,Q.t]
  have hx (g : H) (l : ι) : X (f*g) l = X g l := by
    have E := W.x (f*g) l
    rw [eq,Q.x,ht] at E
    exact (add_right_cancel E).symm
  refine ⟨d-e,ht,fun g l => by rw [zero_mul,add_zero]; exact hx g l,fun g l => ?_⟩
  have E := W.z (f*g) l
  rw [eq,Q.z,ht,hx] at E
  change Z (f*g) l = _
  linear_combination E.symm

private theorem progression {f : ℕ → ℂ} {x y : ℂ} (h : ∀ n, f n = x + n*y)
    (hy : y ≠ 0) : Function.Injective f := by
  intro n m e
  rw [h n, h m] at e
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hy (add_left_cancel e))

theorem Shear.lines (P : Shear T X Z w a b c) (Q : Shear T X Z v (8*a) (32*b) d)
    (ha : a ≠ 0) (hb : b ≠ 0) (i j : ι)
    (ht : T 1 i ≠ 0) (hz : T 1 j = 0) (hx : X 1 j ≠ 0) :
    ∃ p q : ℕ → H, (∀ n, T (p n) i = T 1 i) ∧ (∀ n, X (p n) j = X 1 j) ∧
      Function.Injective (fun n => X (p n) i) ∧ (∀ n, T (q n) i = T 1 i) ∧
      (∀ n, X (q n) j = X 1 j) ∧ (∀ n, X (q n) i = X 1 i) ∧
      Function.Injective (fun n => Z (q n) j) := by
  obtain ⟨e,S⟩ := P.isolate Q
  refine ⟨fun n => w^n,fun n => ((w^8)⁻¹*v)^n,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨_,W⟩ := P.iterate n
    simpa only [mul_one] using W.t 1 i
  · intro n
    obtain ⟨_,W⟩ := P.iterate n
    simpa only [mul_one,hz,mul_zero,add_zero] using W.x 1 j
  · apply progression (x := X 1 i) _ (mul_ne_zero ha ht)
    intro n
    obtain ⟨_,W⟩ := P.iterate n
    simpa only [mul_one,mul_assoc] using W.x 1 i
  · intro n
    obtain ⟨_,W⟩ := S.iterate n
    simpa only [mul_one] using W.t 1 i
  · intro n
    obtain ⟨_,W⟩ := S.iterate n
    simpa only [mul_one,mul_zero,zero_mul,add_zero] using W.x 1 j
  · intro n
    obtain ⟨_,W⟩ := S.iterate n
    simpa only [mul_one,mul_zero,zero_mul,add_zero] using W.x 1 i
  · apply progression (x := Z 1 j) _ (mul_ne_zero (mul_ne_zero (by norm_num : (24:ℂ) ≠ 0) hb) hx)
    intro n
    obtain ⟨_,W⟩ := S.iterate n
    simpa only [mul_one,hz,mul_zero,add_zero,mul_assoc] using W.z 1 j

end PeriodFactor.OneScale

namespace PeriodFactor.Numbers
open OneScale ComplexConjugate LocalEight
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

theorem EightBlock.lines (F : EightBlock) :
    ∃ p q : ℕ → F.G,
      (∀ n, act F.B (F.e 0) (p n) (F.e 0) = F.B (F.e 0) (F.e 0)) ∧
      (∀ n, act F.B (F.e 1) (p n) (F.e 1) = F.B (F.e 1) (F.e 1)) ∧
      Function.Injective (fun n => act F.B (F.e 1) (p n) (F.e 0)) ∧
      (∀ n, act F.B (F.e 0) (q n) (F.e 0) = F.B (F.e 0) (F.e 0)) ∧
      (∀ n, act F.B (F.e 1) (q n) (F.e 1) = F.B (F.e 1) (F.e 1)) ∧
      (∀ n, act F.B (F.e 1) (q n) (F.e 0) = F.B (F.e 1) (F.e 0)) ∧
      Function.Injective (fun n => act F.B (F.e 2) (q n) (F.e 1)) := by
  have he (a b : Fin 3) : F.B (F.e a) (F.e b) = blockEight a b :=
    congrArg (fun L : Matrix (Fin 3) (Fin 3) ℂ => L a b) F.block
  have U := scale (e := F.e) (p := F.p) F.B (leftEight 2) (ratio zetaThree 3) (ratio zetaFive 5)
    (cancel_right F.O.unit F.hodge) (by norm_num [leftEight]) (by simp [leftEight]) (by simp [leftEight])
    (by norm_num [leftEight]) (by norm_num [leftEight]) (by simp [leftEight])
    (by norm_num [leftEight]) (by simp [leftEight])
  have V := scale (e := F.e) (p := F.q) F.B ((leftEight 2).map conj)
    (conj (ratio zetaThree 3)) (conj (ratio zetaFive 5))
    (conjugate F.bar (cancel_right F.O.unit F.hodge)) (by norm_num [leftEight,map_ofNat]) (by simp [leftEight])
    (by simp [leftEight]) (by norm_num [leftEight,map_ofNat]) (by norm_num [leftEight,map_ofNat])
    (by simp [leftEight]) (by change conj (((2:ℂ)^5-1)*ratio zetaFive 5) = _; rw [map_mul,map_sub,map_pow,map_ofNat,map_one]; norm_num) (by simp [leftEight])
  obtain ⟨_,P⟩ := pair U V
  obtain ⟨_,Q⟩ := rescale U P
  have ha : ratio zetaThree 3 ≠ conj (ratio zetaThree 3) := distinct_ratio (by decide) nz3 real3
  have hb : ratio zetaFive 5 ≠ conj (ratio zetaFive 5) := distinct_ratio (by decide) nz5 real5
  have R := P.lines Q (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ha))
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hb)) (F.e 0) (F.e 1)
    (by rw [act_one,he]; exact pow_ne_zero 8 tau_cne)
    (by rw [act_one,he]; rfl)
    (by rw [act_one,he]; exact pow_ne_zero 5 tau_cne)
  simpa only [act_one] using R

end PeriodFactor.Numbers
