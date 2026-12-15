import PeriodFactor.SeedTwo

/-!
# Iterating the weight-eight commutator

The commutator preserves every additive reading. On the central reading
it induces a translation. For the identity and complex conjugation, the
Tate powers cancel and the increment is exactly 3552 ζ(3) ζ(5).
-/

noncomputable section
namespace PeriodFactor.Numbers.SeedMotion
open OddLoops ComplexConjugate

private theorem delta_ratio {a : P} {m : ℕ} (hm : Odd m)
    (ha : conj (a : ℂ) = (a : ℂ)) :
    (ratio a m - conj (ratio a m)) * (tau:ℂ)^m = 2 * (a:ℂ) := by
  have h : conj (tau:ℂ) = -(tau:ℂ) := by
    simp only [coe_tau,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  rw [ratio,map_div₀,map_pow,ha,h,hm.neg_pow,div_neg,sub_neg_eq_add,← two_mul,
    mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ tau_cne)]

theorem displacement :
    888 * (ratio zetaThree 3 - conj (ratio zetaThree 3)) *
      (ratio zetaFive 5 - conj (ratio zetaFive 5)) * (tau:ℂ)^8 =
      3552 * (zetaThree:ℂ) * (zetaFive:ℂ) := by
  have h3 := delta_ratio (m := 3) ⟨1,rfl⟩ real3
  have h5 := delta_ratio (m := 5) ⟨2,rfl⟩ real5
  calc
    _ = 888 * ((ratio zetaThree 3 - conj (ratio zetaThree 3)) * (tau:ℂ)^3) *
        ((ratio zetaFive 5 - conj (ratio zetaFive 5)) * (tau:ℂ)^5) := by ring
    _ = _ := by rw [h3,h5]; ring

theorem increment_ne_zero : 3552 * (zetaThree:ℂ) * (zetaFive:ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) nz3) nz5

theorem displacement_ne_zero :
    888 * (ratio zetaThree 3 - conj (ratio zetaThree 3)) *
      (ratio zetaFive 5 - conj (ratio zetaFive 5)) * (tau:ℂ)^8 ≠ 0 :=
  displacement.symm ▸ increment_ne_zero

variable {H : Type*} [Group H] {t X Z : H → ℂ} {U V : ℂˣ → H} {x x' y y' : ℂ}

theorem commutator (hu : Scale t U) (hv : Scale t V)
    (xu : Step t U 3 x X) (xv : Step t V 3 x' X)
    (zu : Central t U X Z y) (zv : Central t V X Z y') :
    ∃ p : H, Stable t p ∧
      (∀ (m : ℕ) (c d : ℂ) (F : H → ℂ), Step t U m c F → Step t V m d F →
        ∀ g, F (p*g) = F g) ∧
      Moves t p 8 (888 * (x-x') * (y-y')) Z := by
  let s : ℂˣ := Units.mk0 2 (by norm_num)
  let r : ℂˣ := Units.mk0 3 (by norm_num)
  let A := scaleLoop U V s
  let B := scaleLoop U V r
  have hA : Stable t A := loop_scale hu hv s
  have hB : Stable t B := loop_scale hu hv r
  have hAB := (hA.mul hB).inv
  refine ⟨(B*A)*(A*B)⁻¹,(hB.mul hA).mul hAB,?_,?_⟩
  · intro m c d F fu fv g
    have e := loop_agree (p := fun z => ((s:ℂ)^m-1)*(c-d)*z^m)
      (q := fun z => ((r:ℂ)^m-1)*(c-d)*z^m) hA hB
      (loop_motion hu fu fv s) (loop_motion hu fu fv r) ((A*B)⁻¹*g)
    rw [mul_inv_cancel_left] at e
    rw [mul_assoc (B*A),← e]
  · obtain ⟨_,hs⟩ := loop_central hu xu zu zv s
    obtain ⟨_,hr⟩ := loop_central hu xu zu zv r
    intro g
    have e := loop_gap hA hB (loop_motion hu xu xv s) (loop_motion hu xu xv r)
      hs hr ((A*B)⁻¹*g)
    rw [mul_inv_cancel_left,hAB,show (s:ℂ) = 2 from rfl,show (r:ℂ) = 3 from rfl,
      two_three_determinant] at e
    rw [mul_assoc (B*A),add_comm]
    exact sub_eq_iff_eq_add.mp e

variable {I : Type*} {D : OrbitRead I H} {G : GeneratingFrame} (W : SeedMotion D G)

theorem drift :
    ∃ p : H, ∀ n : ℕ, G.before 4 ≤ Agree (D.φ (p^n)) P.val ∧
      D.F W.z (p^n) = (W.z:ℂ) + (n:ℂ) * (3552 * (zetaThree:ℂ) * (zetaFive:ℂ)) := by
  obtain ⟨p,hp,hfix,hz⟩ := commutator (W.scale 1) (W.scale barTwist)
    (W.three 1) (W.three barTwist) (W.central 1) (W.central barTwist)
  have ht (n : ℕ) : D.F tau (p^n) = D.F tau 1 := by simpa only [mul_one] using hp.pow n 1
  refine ⟨p,fun n => ⟨?_,?_⟩⟩
  · rw [← D.start]
    refine W.four_le (g := p^n) (h := 1) ⟨ht n,?_⟩
    intro m _ _ c d F hU hV
    induction n with
    | zero => rw [pow_zero]
    | succ n ih => rw [pow_succ',hfix m c d F hU hV,ih]
  · induction n with
    | zero => rw [pow_zero,D.initial,Nat.cast_zero,zero_mul,add_zero]
    | succ n ih =>
      rw [pow_succ',hz,ht,D.initial,ih,Nat.cast_succ]
      change _ + 888 * (ratio zetaThree 3 - conj (ratio zetaThree 3)) *
        (ratio zetaFive 5 - conj (ratio zetaFive 5)) * (tau:ℂ)^8 = _
      rw [displacement,add_mul,one_mul,add_assoc]


open Polynomial
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

/-- A polynomial with coefficients fixed at every point has one common
numerical lift, so it cannot vanish at the original reading unless it
vanishes at every point in the orbit. -/
theorem transcendental_of_agreement {R : Subalgebra k ℂ} {z : P}
    (φ : ℕ → P →ₐ[k] ℂ) (fix : ∀ n, R ≤ Agree (φ n) P.val)
    (inj : Function.Injective (fun n => φ n z)) :
    Transcendental R (z:ℂ) := by
  have lift (q : R[X]) : ∃ b : P, (b:ℂ) = aeval (z:ℂ) q ∧
      ∀ n, φ n b = aeval (φ n z) q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a,ha,ea⟩ := hp
      obtain ⟨b,hb,eb⟩ := hq
      refine ⟨a+b,?_,fun n => ?_⟩
      · rw [map_add,← ha,← hb]; rfl
      · rw [map_add,ea,eb,map_add]
    | monomial m c =>
      obtain ⟨a,_,ha⟩ := fix 0 c.property
      have hc : (a:ℂ) = (c:ℂ) := ha
      refine ⟨a*z^m,?_,fun n => ?_⟩
      · rw [aeval_monomial]
        change (a:ℂ) * (z:ℂ)^m = (c:ℂ) * (z:ℂ)^m
        rw [hc]
      · have h : φ n a = P.val a := agree.mp (fix n (hc.symm ▸ c.property))
        rw [map_mul,h,map_pow,aeval_monomial]
        exact congrArg (fun x => x * (φ n z)^m) hc
  apply transcendental_iff.mpr
  intro q hq
  obtain ⟨b,hb,he⟩ := lift q
  have hz : b = 0 := Subtype.ext (hb.trans hq)
  apply Polynomial.map_injective (algebraMap R ℂ) (show Function.Injective R.val from
    Subtype.val_injective)
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  rw [Set.mem_setOf_eq,eval_map_algebraMap,← he,hz,map_zero,Polynomial.map_zero,eval_zero]

/-- Conditional transcendence over the entire preceding subalgebra. -/
theorem transcendental : Transcendental (G.before 4) (W.z:ℂ) := by
  obtain ⟨p,hp⟩ := W.drift
  apply transcendental_of_agreement (fun n => D.φ (p^n)) (fun n => (hp n).1)
  intro m n e
  change D.F W.z (p^m) = D.F W.z (p^n) at e
  rw [(hp m).2,(hp n).2] at e
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ increment_ne_zero (add_left_cancel e))

end PeriodFactor.Numbers.SeedMotion
