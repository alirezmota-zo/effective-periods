import PeriodFactor.AffineLift
import PeriodFactor.Displacement
import PeriodFactor.RightMatrix

/-!
# Recovering a translation from the locus of a comparison matrix

The geometric input is closure of the invertible locus under
B · Q⁻¹ · R for ground-field points Q and R. No choice of a Jordan
decomposition or algebraic-group quotient is part of the input.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]

def Realizes (b : ι → K) (j : ι) (u v : k) : Prop :=
  ∃ M : Matrix ι ι k, IsUnit M ∧ Preserves b M ∧
    move b M j = b j * algebraMap k K u + algebraMap k K v

theorem realizes_one (b : ι → K) (j : ι) : Realizes b j (1 : k) 0 := by
  exact ⟨1,isUnit_one, by intro p h; rwa [move_one], by simp [move_one]⟩

theorem realizes_mul (b : ι → K) (j : ι) (a c u v : k)
    (h : Realizes b j a c) (h' : Realizes b j u v) : Realizes b j (a*u) (c*u+v) := by
  obtain ⟨M,hM,hm,em⟩ := h
  obtain ⟨N,hN,hn,en⟩ := h'
  refine ⟨M*N,hM.mul hN,preserves_mul hm hn,?_⟩
  have e := hm (aeval (move X N) (X j) - (X j * C u + C v))
    (by rw [map_sub,eval_move,aeval_X,map_add,map_mul,aeval_X,aeval_C,aeval_C,en,sub_self])
  rw [map_sub,eval_move,aeval_X,map_add,map_mul,aeval_X,aeval_C,aeval_C,sub_eq_zero] at e
  rw [move_mul,e,em,map_mul,map_add,map_mul]
  ring

def restore {R : Type*} (q : ι × ι → R) : Matrix ι ι R := Matrix.of fun i j => q (i,j)

def detPoly (ι k : Type*) [Fintype ι] [DecidableEq ι] [Field k] :
    MvPolynomial (ι × ι) k := (restore X).det

theorem eval_det (b : ι × ι → K) : aeval b (detPoly ι k) = (restore b).det := by
  let φ := (aeval (R := k) b).toRingHom
  change φ (restore X).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact aeval_X b (i,j)

/-- Ternary closure only at the distinguished matrix and two algebraic points. -/
def Ternary (k : Type*) [Field k] {K ι : Type*} [Field K] [Algebra k K]
    [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K) : Prop :=
  ∀ Q R : Matrix ι ι k, Point (flat B) (flat Q) → Point (flat B) (flat R) →
    IsUnit Q → IsUnit R → ∀ p : MvPolynomial (ι × ι) k,
      aeval (flat B) p = 0 →
      aeval (flat (B * (Q⁻¹ * R).map (algebraMap k K))) p = 0

def TwoRows {R : Type*} [Zero R] [One R] (B : Matrix ι ι R) (i j : ι) : Prop :=
  (∀ l, B i l = if l = i then B i i else 0) ∧
    ∀ l, B j l = if l = i then B j i else if l = j then 1 else 0

omit [Fintype ι] in
theorem TwoRows.point {B : Matrix ι ι K} {i j : ι} (h : TwoRows B i j)
    {q : ι × ι → k} (hq : Point (flat B) q) : TwoRows (restore q) i j := by
  constructor
  · intro l
    split
    · subst l; rfl
    · rename_i hl
      have e := hq (X (i,l)) (by rw [aeval_X]; exact (h.1 l).trans (if_neg hl))
      rwa [aeval_X] at e
  · intro l
    split
    · subst l; rfl
    · rename_i hl
      split
      · rename_i hj
        have e := hq (X (j,l) - 1) (by
          rw [map_sub,aeval_X,map_one,sub_eq_zero]
          exact (h.2 l).trans ((if_neg hl).trans (if_pos hj)))
        rwa [map_sub,aeval_X,map_one,sub_eq_zero] at e
      · rename_i hj
        have e := hq (X (j,l)) (by
          rw [aeval_X]
          exact (h.2 l).trans ((if_neg hl).trans (if_neg hj)))
        rwa [aeval_X] at e

theorem ternary_shift [IsAlgClosed k] {B : Matrix ι ι K} {i j : ι}
    (hb : IsUnit B) (he : i ≠ j) (h : TwoRows B i j) (ht : Ternary k B)
    (hf : AffineFree k (B i i) (B j i)) : Shift k (flat B) (B j i) := by
  let D := detPoly ι k
  let T : MvPolynomial (ι × ι) k := X (i,i)
  let Y : MvPolynomial (ι × ι) k := X (j,i)
  let G := Good (flat B) D T
  let t := fun q : ι × ι → k => aeval q T
  let y := fun q : ι × ι → k => aeval q Y
  have htq (q : ι × ι → k) : t q = q (i,i) := aeval_X _ _
  have hyq (q : ι × ι → k) : y q = q (j,i) := aeval_X _ _
  have hd : aeval (flat B) D ≠ 0 := by
    rw [show D = detPoly ι k from rfl,eval_det]
    exact (B.isUnit_iff_isUnit_det.mp hb).ne_zero
  have hf' : AffineFree k (aeval (flat B) T) (aeval (flat B) Y) := by
    simp only [T,Y,aeval_X]; exact hf
  have unit (q) (hq : G q) : IsUnit (restore q) := by
    rw [Matrix.isUnit_iff_isUnit_det,← eval_det (k := k),isUnit_iff_ne_zero]
    exact hq.2.1
  have lifts (q r) (hq : G q) (hr : G r) :
      Realizes (flat B) (j,i) (t r / t q) (y r - y q * (t r / t q)) := by
    let Q := restore q
    let R := restore r
    have hm : IsUnit (Q⁻¹ * R) :=
      (Matrix.isUnit_nonsing_inv_iff.mpr (unit q hq)).mul (unit r hr)
    obtain ⟨L,hL,e⟩ := right_matrix B (Q⁻¹ * R) hm
    have rows := h.point hq.1
    refine ⟨L,hL,fun p hp => ?_,?_⟩
    · rw [e]
      exact ht Q R hq.1 hr.1 (unit q hq) (unit r hr) p hp
    · rw [e,htq,htq,hyq,hyq]
      exact block_motion B Q R (unit q hq) i j rows.1 rows.2
        (by change q (i,i) ≠ 0; rw [← htq q]; exact hq.2.2) h.2 he
  have sp (a c d : k) (hh : ∀ q r, G q → G r →
      a * (t r/t q) + c * (y r - y q * (t r/t q)) + d = 0) :
      a = 0 ∧ c = 0 ∧ d = 0 := by
    apply span hd hf' (Z := fun u v => a*u + c*v + d = 0) hh a c d
    exact fun _ _ e => e
  obtain ⟨d,hd',M,hu,hp,e⟩ := translate_pairs (T := t) (Y := y) (G := G)
    (fun _ hq => hq.2.2) sp (realizes_mul (flat B) (j,i)) (realizes_one _ _) lifts
  refine ⟨M,Y,d,hu,hp,aeval_X _ _,hd',?_⟩
  rw [show Y = X (j,i) from rfl,aeval_X,e,map_one,mul_one]
  rfl

end PeriodFactor.FiniteMotion

