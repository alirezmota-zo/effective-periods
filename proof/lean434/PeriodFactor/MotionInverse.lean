import PeriodFactor.MotionPoly

/-!
# Reflection of relations under an invertible motion

A polynomial relation on the first moved tuple persists on every later
tuple. Each exponential base is a unit, so vanishing on the shifted orbit
forces vanishing at the original tuple as well.
-/

namespace PeriodFactor.FiniteMotion
open Polynomial
noncomputable section

variable {k A : Type*} [Field k] [CommRing A] [IsDomain A] [CharZero A] [Algebra k A]

private theorem initial_zero {f : ℕ → A} {p : A[X]} (hf : ExpPoly k f p)
    (h : ∀ n, f (n + 1) = 0) : f 0 = 0 := by
  obtain ⟨s,r,_,hr,_⟩ := hf.representation
  let a := fun u : kˣ => algebraMap k A (u : k)
  have ha (u : kˣ) (_ : u ∈ s) : a u ≠ 0 := (u.isUnit.map (algebraMap k A)).ne_zero
  have hi : Set.InjOn a ↑s := fun _ _ _ _ e => Units.ext ((algebraMap k A).injective e)
  let q := fun u => C (a u) * taylor 1 (r u)
  have shift (n : ℕ) : ∑ u ∈ s, a u ^ n * (q u).eval (n : A) = 0 := by
    rw [← h n,hr]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [q,a,eval_mul,eval_C,taylor_apply,eval_comp,eval_add,eval_X,
      Nat.cast_succ,pow_succ,mul_assoc]
  have hz := ExpUnique.unique s a q ha hi shift
  rw [hr]
  refine Finset.sum_eq_zero fun u hu => ?_
  have he := congrArg (Polynomial.eval (-1 : A)) (hz u hu)
  simp only [q,eval_mul,eval_C,taylor_apply,eval_comp,eval_add,eval_X,
    neg_add_cancel,eval_zero] at he
  rw [Nat.cast_zero,(mul_eq_zero.mp he).resolve_left (ha u hu),mul_zero]

variable {ι : Type*} [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι]
    {b : ι → A}

/-- An invertible linear motion that preserves all relations also reflects
every relation. -/
theorem reflect {M : Matrix ι ι k} (hu : IsUnit M) (h : Preserves b M)
    (p : MvPolynomial ι k) (hp : MvPolynomial.aeval (move b M) p = 0) :
    MvPolynomial.aeval b p = 0 := by
  obtain ⟨q,hq⟩ := observable b hu p
  let r := MvPolynomial.aeval (move (MvPolynomial.X : ι → MvPolynomial ι k) M) p
  have hr : MvPolynomial.aeval b r = 0 := (eval_move b M p).trans hp
  have later (n : ℕ) : MvPolynomial.aeval (move b (M ^ (n+1))) p = 0 := by
    have he := iterate h n r hr
    rw [pow_succ,move_mul,← eval_move]
    exact he
  simpa only [pow_zero,move_one] using initial_zero hq later

end
end PeriodFactor.FiniteMotion
