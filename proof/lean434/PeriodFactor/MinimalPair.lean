import PeriodFactor.OddPair

/-!
# Conjugation alone and the algebraic alternative for a real entry

For a two-row block with imaginary scale t, a conjugation-stable group
over a single block supplies a point with algebraic scale and reading
2y minus an algebraic number. If y is transcendental, this suffices for
the prime test. No prescribed cocharacter or nontrivial scaling is needed.
-/

noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion MvPolynomial ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

namespace PairBlock
variable {t y : P} (F : PairBlock t y)

/-- Only the presence of conjugates in this one group is required. -/
def RealGroup : Prop :=
  ∀ g ∈ F.G, ∃ h ∈ F.G,
    (h : Matrix F.ix F.ix ℂ) = (g : Matrix F.ix F.ix ℂ).map conj

theorem specialize (p : MvPolynomial (F.ix × F.ix) k)
    (hp : aeval (flat F.B) p ≠ 0) :
    ∃ Q : Matrix F.ix F.ix k, Point (flat F.B) (flat Q) ∧ IsUnit Q ∧ aeval (flat Q) p ≠ 0 := by
  have hD : aeval (flat F.B) (detPoly F.ix k) ≠ 0 := by
    rw [FiniteMotion.eval_det]
    exact (F.B.isUnit_iff_isUnit_det.mp F.O.unit).ne_zero
  obtain ⟨q,hq,h⟩ := exists_point (b := flat F.B) (detPoly F.ix k * p)
    (by rw [map_mul]; exact mul_ne_zero hD hp)
  rw [map_mul,FiniteMotion.eval_det] at h
  exact ⟨restore q,hq, (restore q).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h)),right_ne_zero_of_mul h⟩

private theorem scaled {ι : Type} [Fintype ι] [DecidableEq ι]
    {B M : Matrix ι ι ℂ} {i j : ι} (hb : TwoRows B i j) (hne : i ≠ j) :
    (B.map conj * M) i i = conj (B i i) * M i i ∧
    (B.map conj * M) j i = conj (B j i) * M i i + M j i := by
  have row (l : ι) :
      B j l = (if l = i then B j i else 0) + (if l = j then 1 else 0) := by
    by_cases hl : l = i
    · subst l; simp [hne]
    · simp [hb.2 l,hl]
  constructor
  · rw [Matrix.mul_apply]
    conv_lhs => arg 2; ext l; rw [Matrix.map_apply,hb.1 l]
    simp [apply_ite conj,ite_mul]
  · rw [Matrix.mul_apply]
    conv_lhs => arg 2; ext l; rw [Matrix.map_apply,row l,map_add,add_mul]
    rw [Finset.sum_add_distrib]
    simp [apply_ite conj,ite_mul]

theorem reflected (h : F.RealGroup) (ht : (t : ℂ) ≠ 0)
    (hb : conj (t : ℂ) = -(t : ℂ)) (hr : conj (y : ℂ) = (y : ℂ)) :
    ∃ r v : k, F.hits (r : ℂ) (2*(y : ℂ) - (v : ℂ)) := by
  obtain ⟨Q,hQ,uQ,_⟩ := F.specialize 1 (by rw [map_one]; exact one_ne_zero)
  obtain ⟨g,hg,eg⟩ := F.O.lift Q hQ uQ
  obtain ⟨l,hl,el⟩ := h g hg
  let R := Q.map (algebraMap k ℂ)
  have ru : TwoRows R F.i F.j := by
    have e : TwoRows Q F.i F.j := F.rows.point hQ
    constructor
    · intro m; simp only [R,Matrix.map_apply]; rw [e.1 m, apply_ite (algebraMap k ℂ), map_zero]
    · intro m; simp only [R,Matrix.map_apply]; rw [e.2 m, apply_ite (algebraMap k ℂ), apply_ite (algebraMap k ℂ), map_zero, map_one]
  have eb : IsUnit (F.B.map conj) := by
    exact F.O.unit.map (RingHom.mapMatrix (conj : ℂ →+* ℂ))
  let M := (F.B.map conj)⁻¹ * F.B
  have em : F.B.map conj * M = F.B :=
    (F.B.map conj).mul_nonsing_inv_cancel_left _ ((F.B.map conj).isUnit_iff_isUnit_det.mp eb)
  obtain ⟨a,b⟩ := scaled (M := M) F.rows F.ne
  rw [em,F.scale,hb] at a
  rw [em,F.value,hr] at b
  have ma : M F.i F.i = -1 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr ht)
    rw [← a,mul_neg_one,neg_neg]
  have mb : M F.j F.i = 2*(y:ℂ) := by rw [ma] at b; linear_combination -b
  have erl : (l : Matrix F.ix F.ix ℂ) * F.B = R.map conj * M := by
    rw [el, show R = _ from eg.symm, Matrix.map_mul,Matrix.mul_assoc,em]
  obtain ⟨c,d⟩ := scaled (M := M) ru F.ne
  refine ⟨-Galois.bar (Q F.i F.i), Galois.bar (Q F.j F.i), l, hl, ?_, ?_⟩
  · rw [erl,c,ma,mul_neg_one]; rfl
  · rw [erl,d,ma,mb,mul_neg_one,add_comm,sub_eq_add_neg]; rfl


private theorem exclude {x : ℂ} (hx : Transcendental ℚ x) (a : k) :
    x ≠ (a : ℂ) :=
  fun e => hx (e.symm ▸ mem_algebraicClosure_iff.mp a.property)

theorem free_of_realGroup (h : F.RealGroup) (ht : Transcendental ℚ (t : ℂ))
    (hb : conj (t : ℂ) = -(t : ℂ)) (hr : conj (y : ℂ) = (y : ℂ))
    (hy : Transcendental ℚ (y : ℂ)) : AffineFree k (t : ℂ) (y : ℂ) := by
  obtain ⟨r,v,hv⟩ := F.reflected h (exclude ht 0) hb hr
  intro a c d e
  change (a : ℂ) * (t : ℂ) + (c : ℂ) * (y : ℂ) + (d : ℂ) = 0 at e
  have eq := F.carry hv a c d e
  have hc : (c : ℂ) = 0 := by
    by_contra n
    apply exclude hy ((c*v-a*r-d)/(2*c))
    change (y:ℂ) = ((c:ℂ)*v-a*r-d)/(((2:k):ℂ)*c)
    rw [show ((2:k):ℂ) = 2 from map_ofNat (algebraMap k ℂ) 2]
    apply (eq_div_iff (mul_ne_zero (by norm_num) n)).mpr
    linear_combination eq
  rw [hc,zero_mul,add_zero] at e
  have ha : (a : ℂ) = 0 := by
    by_contra n
    apply exclude ht (-d/a)
    change (t:ℂ) = -(d : ℂ)/a
    exact (eq_div_iff n).mpr ((mul_comm _ _).trans (eq_neg_of_add_eq_zero_left e))
  rw [ha,zero_mul,zero_add] at e
  exact ⟨Subtype.ext ha,Subtype.ext hc,Subtype.ext e⟩

theorem shift_of_algebraic_scale (ht : (t : ℂ) ≠ 0) (ha : IsAlgebraic ℚ (t : ℂ))
    (hy : Transcendental ℚ (y : ℂ)) : Shift k (flat F.B) (y : ℂ) := by
  let t₀ : k := ⟨(t:ℂ),mem_algebraicClosure_iff.mpr ha⟩
  have fixed (Q : Matrix F.ix F.ix k) (hQ : Point (flat F.B) (flat Q)) :
      Q F.i F.i = t₀ := by
    have he := hQ (X (F.i,F.i) - C t₀)
      (by rw [map_sub,aeval_X,aeval_C,sub_eq_zero]; exact F.scale)
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at he
    exact he
  obtain ⟨Q,hQ,uQ,_⟩ := F.specialize 1 (by rw [map_one]; exact one_ne_zero)
  obtain ⟨R,hR,uR,hyR⟩ := F.specialize (X (F.j,F.i) - C (Q F.j F.i))
    (by rw [map_sub,aeval_X,aeval_C,flat,F.value]; exact sub_ne_zero.mpr (exclude hy _))
  rw [map_sub,aeval_X,aeval_C] at hyR
  have hu : IsUnit (Q⁻¹ * R) := (Matrix.isUnit_nonsing_inv_iff.mpr uQ).mul uR
  obtain ⟨L,hL,e⟩ := right_matrix F.B (Q⁻¹ * R) hu
  refine ⟨L,X (F.j,F.i),R F.j F.i - Q F.j F.i,hL,?_,?_,hyR,?_⟩
  · intro p hp
    rw [e]
    exact F.O.ternary Q R hQ hR uQ uR p hp
  · rw [aeval_X]; exact F.value
  · have hq : TwoRows Q F.i F.j := F.rows.point hQ
    have h₀ : t₀ ≠ 0 := fun he => ht (congrArg Subtype.val he)
    rw [aeval_X,e,flat,block_motion _ _ _ uQ F.i F.j hq.1 hq.2
      (by rw [fixed Q hQ]; exact h₀) F.rows.2 F.ne,F.value,fixed Q hQ,fixed R hR,
      div_self h₀,map_one,mul_one,mul_one]

theorem transcendental_of_change (g : F.G)
    (hg : ((g.val : Matrix F.ix F.ix ℂ) * F.B) F.j F.i ≠ (y : ℂ)) :
    Transcendental ℚ (y : ℂ) := by
  intro ha
  let u : k := ⟨(y:ℂ),mem_algebraicClosure_iff.mpr ha⟩
  have he := F.O.generic g.val g.property (X (F.j,F.i) - C u)
    (by rw [map_sub,aeval_X,aeval_C,sub_eq_zero]; exact F.value)
  rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at he
  exact hg he

end PairBlock

def HasRealPair (t y : P) : Prop := ∃ F : PairBlock t y, F.RealGroup

theorem PairCover.prime_of_transcendental {t y : P} (D : PairCover t y)
    (R : HasRealPair t y) (ht : (t : ℂ) ≠ 0)
    (hb : conj (t : ℂ) = -(t : ℂ)) (hr : conj (y : ℂ) = (y : ℂ))
    (hy : Transcendental ℚ (y : ℂ)) : Prime y := by
  by_cases ha : IsAlgebraic ℚ (t : ℂ)
  · apply Windows.prime (k := k)
    intro a b c
    obtain ⟨F,hF⟩ := D a b c
    exact ⟨F.ix × F.ix,inferInstance,inferInstance,liftTuple P (flat F.B) F.effective,
      lift_mem F.effective (hF a (by simp)),lift_mem F.effective (hF b (by simp)),
      lift_mem F.effective (hF c (by simp)),
      lift_shift F.effective (F.shift_of_algebraic_scale ht ha hy)⟩
  · obtain ⟨F,hF⟩ := R
    exact D.cover.prime (F.free_of_realGroup hF ha hb hr hy)

theorem PairCover.alternative {t y : P} (D : PairCover t y)
    (R : HasRealPair t y) (ht : (t : ℂ) ≠ 0)
    (hb : conj (t : ℂ) = -(t : ℂ)) (hr : conj (y : ℂ) = (y : ℂ)) :
    IsAlgebraic ℚ (y : ℂ) ∨ Prime y :=
  or_iff_not_imp_left.mpr (D.prime_of_transcendental R ht hb hr)


theorem prime_transcendental {y : P} (h : Prime y) : Transcendental ℚ (y : ℂ) := by
  intro ha
  let a : k := ⟨y,mem_algebraicClosure_iff.mpr ha⟩
  have e : algebraMap k P a = y := rfl
  have hn : a ≠ 0 := by
    intro h0
    rw [h0,map_zero] at e
    exact h.ne_zero e.symm
  exact h.not_unit (e ▸ (isUnit_iff_ne_zero.mpr hn).map (algebraMap k P))

theorem PairCover.prime_iff {t y : P} (D : PairCover t y)
    (R : HasRealPair t y) (ht : (t : ℂ) ≠ 0)
    (hb : conj (t : ℂ) = -(t : ℂ)) (hr : conj (y : ℂ) = (y : ℂ)) :
    Prime y ↔ Transcendental ℚ (y : ℂ) :=
  ⟨prime_transcendental,D.prime_of_transcendental R ht hb hr⟩

theorem PairBlock.change_iff {t y : P} (F : PairBlock t y) :
    (∃ g : F.G, ((g.val : Matrix F.ix F.ix ℂ) * F.B) F.j F.i ≠ (y : ℂ)) ↔
      Transcendental ℚ (y : ℂ) := by
  constructor
  · rintro ⟨g,h⟩
    exact F.transcendental_of_change g h
  · intro hy
    obtain ⟨Q,hQ,uQ,_⟩ := F.specialize 1 (by rw [map_one]; exact one_ne_zero)
    obtain ⟨g,hg,eg⟩ := F.O.lift Q hQ uQ
    refine ⟨⟨g,hg⟩, ?_⟩
    change ((g : Matrix F.ix F.ix ℂ) * F.B) F.j F.i ≠ (y : ℂ)
    rw [eg]
    exact (PairBlock.exclude hy (Q F.j F.i)).symm

theorem PairCover.prime_iff_change {t y : P} (D : PairCover t y)
    (F : PairBlock t y) (R : F.RealGroup) (ht : (t : ℂ) ≠ 0)
    (hb : conj (t : ℂ) = -(t : ℂ)) (hr : conj (y : ℂ) = (y : ℂ)) :
    Prime y ↔ ∃ g : F.G, ((g.val : Matrix F.ix F.ix ℂ) * F.B) F.j F.i ≠ (y : ℂ) :=
  (D.prime_iff ⟨F,R⟩ ht hb hr).trans F.change_iff.symm

private theorem imag_tau : conj (tau : ℂ) = -(tau : ℂ) := by
  simp only [coe_tau,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,mul_neg]

theorem logTwo_prime_iff (D : PairCover tau logTwo) (R : HasRealPair tau logTwo) :
    Prime logTwo ↔ Transcendental ℚ (Real.log 2 : ℂ) := by
  have h : (logTwo : ℂ) = (Real.log 2 : ℝ) := by
    rw [coe_logTwo,Complex.ofReal_log (by norm_num),Complex.ofReal_ofNat]
  rw [D.prime_iff R tau_cne imag_tau (by rw [h,Complex.conj_ofReal]),h]

theorem zetaThree_prime_iff (D : PairCover (tau^3) zetaThree)
    (R : HasRealPair (tau^3) zetaThree) :
    Prime zetaThree ↔ Transcendental ℚ (riemannZeta 3) := by
  exact D.prime_iff R (pow_ne_zero 3 tau_cne) (by
    change conj ((tau:ℂ)^3) = -(tau:ℂ)^3
    rw [map_pow,imag_tau,show (- (tau:ℂ))^3 = -(tau:ℂ)^3 by ring]) real3

end PeriodFactor.Numbers
