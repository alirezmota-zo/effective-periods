import PeriodFactor.MotionPoly

/-!
# Polynomial deformation by a single discrete motion

The polynomial part map descends from the free algebra and preserves
any observed additive drift. Neither a one-parameter subgroup nor
compatibility of different matrices is assumed.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open Polynomial

variable {k A ι : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
    [Algebra k A] [IsDomain A] [CharZero A] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι k} {b : ι → A}

theorem deform (hM : IsUnit M) (h : Preserves b M)
    (hb : Function.Surjective (MvPolynomial.aeval b : MvPolynomial ι k → A)) :
    ∃ F : A →ₐ[k] Polynomial A,
      (∀ a, (F a).eval 0 = a) ∧
      ∀ (p : MvPolynomial ι k) (d : k),
        MvPolynomial.aeval (move b M) p = MvPolynomial.aeval b p + algebraMap k A d →
        F (MvPolynomial.aeval b p) =
          C (MvPolynomial.aeval b p) + C (algebraMap k A d) * X := by
  choose P hP using hb
  choose Q hQ using fun a => observable b hM (P a)
  have rel {p q : MvPolynomial ι k} (e : MvPolynomial.aeval b p = MvPolynomial.aeval b q)
      (n : ℕ) : MvPolynomial.aeval (move b (M^n)) p =
        MvPolynomial.aeval (move b (M^n)) q := by
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact iterate h n _ (by rw [map_sub,e,sub_self]))
  have sc (d : k) : Q (algebraMap k A d) = C (algebraMap k A d) := by
    apply (hQ _).unique (ExpPoly.const k _)
    intro n
    exact (rel ((hP _).trans (MvPolynomial.aeval_C b d).symm) n).trans
      (MvPolynomial.aeval_C _ d)
  let F : A →ₐ[k] Polynomial A :=
    { toFun := Q
      map_zero' := by simpa using sc 0
      map_one' := by simpa using sc 1
      map_add' := by
        intro a c
        apply (hQ _).unique ((hQ a).add (hQ c))
        intro n
        exact (rel (q := P a + P c) (by rw [hP,map_add,hP,hP]) n).trans (map_add _ _ _)
      map_mul' := by
        intro a c
        apply (hQ _).unique ((hQ a).mul (hQ c))
        intro n
        exact (rel (q := P a * P c) (by rw [hP,map_mul,hP,hP]) n).trans (map_mul _ _ _)
      commutes' := sc }
  refine ⟨F,fun a => ?_,fun p d hd => ?_⟩
  · change (Q a).eval 0 = a
    rw [(hQ a).at_zero,pow_zero,move_one,hP]
  · apply (hQ _).unique ((ExpPoly.const k _).add ((ExpPoly.const k _).mul (ExpPoly.nat k A)))
    intro n
    refine (rel (hP (MvPolynomial.aeval b p)) n).trans ?_
    induction n with
    | zero => simp only [pow_zero,move_one,Nat.cast_zero,mul_zero,add_zero]
    | succ n ih =>
      have step := rel (p := MvPolynomial.aeval (move MvPolynomial.X M) p)
        (q := p + MvPolynomial.C d) (by rw [eval_move,hd,map_add,MvPolynomial.aeval_C]) n
      rw [eval_move,← move_mul,map_add,MvPolynomial.aeval_C] at step
      rw [pow_succ,step,ih,Nat.cast_succ,mul_add,mul_one,add_assoc]

end PeriodFactor.FiniteMotion

