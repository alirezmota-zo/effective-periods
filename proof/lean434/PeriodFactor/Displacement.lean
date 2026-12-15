import PeriodFactor.Stages
import PeriodFactor.PointSpan

/-!
# From one nonzero additive displacement to primality

A matrix need only move a chosen observable by a nonzero scalar, which
may depend on the finite set. The proof specializes a polynomial identity
at the parameter that sets the observable to zero.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open Polynomial
variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]

def Shift (k : Type*) [Field k] {A ι : Type*} [CommRing A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] (b : ι → A) (y : A) : Prop :=
  ∃ (M : Matrix ι ι k) (p : MvPolynomial ι k) (d : k), IsUnit M ∧ Preserves b M ∧
    MvPolynomial.aeval b p = y ∧ d ≠ 0 ∧ MvPolynomial.aeval (move b M) p = y + algebraMap k A d

def Windows (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A] (y : A) : Prop :=
  ∀ a c e : A, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : ι → A),
    a ∈ Algebra.adjoin k (Set.range b) ∧ c ∈ Algebra.adjoin k (Set.range b) ∧
    e ∈ Algebra.adjoin k (Set.range b) ∧ Shift k b y

variable [IsAlgClosed k] [CharZero k] [IsDomain A] [CharZero A] {y : A}

theorem Windows.poly (W : Windows k y) {a c e : A} (h : a*c = y*e) :
    ∃ (d : k) (u v w : Polynomial A), d ≠ 0 ∧ u.eval 0 = a ∧ v.eval 0 = c ∧
      (a = 1 → u = 1) ∧ (c = 1 → v = 1) ∧
      u*v = (C y + C (algebraMap k A d)*X)*w := by
  obtain ⟨ι,fi,di,b,ha,hc,he,M,p,d,hM,hr,hp,hd,hy⟩ := W a c e
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hc he
  obtain ⟨r,hr'⟩ := ha
  obtain ⟨s,hs⟩ := hc
  obtain ⟨t,ht⟩ := he
  change MvPolynomial.aeval b r = a at hr'
  change MvPolynomial.aeval b s = c at hs
  change MvPolynomial.aeval b t = e at ht
  obtain ⟨u,hu⟩ := observable b hM r
  obtain ⟨v,hv⟩ := observable b hM s
  obtain ⟨w,hw⟩ := observable b hM t
  refine ⟨d,u,v,w,hd,?_,?_,?_,?_,?_⟩
  · rw [hu.at_zero,pow_zero,move_one,hr']
  · rw [hv.at_zero,pow_zero,move_one,hs]
  · intro h1
    rw [← map_one (C : A →+* Polynomial A)]
    apply hu.unique (ExpPoly.const k _)
    intro n
    have h' := iterate hr n (r - 1) (by rw [map_sub,hr',h1,map_one,sub_self])
    rwa [map_sub,map_one,sub_eq_zero] at h'
  · intro h1
    rw [← map_one (C : A →+* Polynomial A)]
    apply hv.unique (ExpPoly.const k _)
    intro n
    have h' := iterate hr n (s - 1) (by rw [map_sub,hs,h1,map_one,sub_self])
    rwa [map_sub,map_one,sub_eq_zero] at h'
  have drift' (n : ℕ) : MvPolynomial.aeval (move b (M^n)) p =
      y + algebraMap k A d * (n : A) := by
    induction n with
    | zero => simp [move_one,hp]
    | succ n ih =>
      have step := iterate hr n (MvPolynomial.aeval (move MvPolynomial.X M) p -
        (p + MvPolynomial.C d)) (by rw [map_sub,eval_move,hy,map_add,hp,
          MvPolynomial.aeval_C,sub_self])
      rw [map_sub,eval_move,← move_mul,map_add,MvPolynomial.aeval_C,sub_eq_zero] at step
      rw [pow_succ,step,ih,Nat.cast_succ,mul_add,mul_one,add_assoc]
  apply (hu.mul hv).unique (((ExpPoly.const k y).add
    ((ExpPoly.const k (algebraMap k A d)).mul (ExpPoly.nat k A))).mul hw)
  intro n
  have eq := iterate hr n (r*s - p*t)
    (by rw [map_sub,map_mul,map_mul,hr',hs,hp,ht,h,sub_self])
  rw [map_sub,map_mul,map_mul,drift',sub_eq_zero] at eq
  exact eq

theorem Windows.prime (W : Windows k y) : Prime y := by
  have vanish (d : k) (hd : d ≠ 0) :
      (C y + C (algebraMap k A d)*X).eval (-(y * algebraMap k A d⁻¹)) = 0 := by
    rw [eval_add,eval_C,eval_mul,eval_C,eval_X,mul_neg,mul_left_comm,← map_mul,
      mul_inv_cancel₀ hd,map_one,mul_one,add_neg_cancel]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨ι,fi,di,b,_,_,_,M,p,d,_,hr,hp,hd,hy⟩ := W 0 0 0
    intro h
    rw [hr p (hp.trans h),h,zero_add] at hy
    exact hd ((algebraMap k A).injective (hy.symm.trans (map_zero _).symm))
  · intro h
    obtain ⟨e,he⟩ := (h.dvd : y ∣ (1:A))
    obtain ⟨d,u,v,w,hd,_,_,hu,hv,eq⟩ := W.poly (a := 1) (c := 1) (e := e)
      (by rw [one_mul]; exact he)
    have zero := congrArg (eval (-(y * algebraMap k A d⁻¹))) eq
    rw [hu rfl,hv rfl,one_mul,eval_one,eval_mul,vanish d hd,zero_mul] at zero
    exact one_ne_zero zero
  · rintro a c ⟨e,he⟩
    obtain ⟨d,u,v,w,hd,hu,hv,_,_,eq⟩ := W.poly he
    let z := -(y * algebraMap k A d⁻¹)
    have zero := congrArg (eval z) eq
    have hvz := vanish d hd
    rw [eval_mul,eval_mul] at zero
    unfold z at zero
    rw [hvz,zero_mul] at zero
    have aux {q : Polynomial A} (hq : q.eval z = 0) : y ∣ q.eval 0 := by
      have hh := sub_dvd_eval_sub 0 z q
      rw [hq,sub_zero] at hh
      exact dvd_trans (by simp [z]) hh
    rw [← hu,← hv]
    exact (mul_eq_zero.mp zero).imp aux aux

end PeriodFactor.FiniteMotion

