import PeriodFactor.OneScale
import PeriodFactor.ConcreteEight
import PeriodFactor.TripleShift

/-!
# A finite three-row test for primality of the numerical double zeta value

The only motion tested is an untwisted doubling on the distinguished
rows of the original point, together with membership of its conjugate.
No assumptions on higher weights, other Hodge directions or global
compatibility of the finite comparison groups are needed.
-/

noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion OneScale ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

namespace LocalEight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (Matrix ι ι ℂ)ˣ}

def rows (e : Fin 3 → ι) (B : Matrix ι ι ℂ) : Matrix (Fin 3) ι ℂ :=
  B.submatrix e id

omit [DecidableEq ι] in
theorem rows_mul (e : Fin 3 → ι) (B C : Matrix ι ι ℂ) :
    rows e (B*C) = rows e B * C := rfl

theorem cancel_right {e : Fin 3 → ι} {B p : Matrix ι ι ℂ} (hb : IsUnit B)
    (h : rows e (p * B) = leftEight 2 * rows e B) :
    ∀ Y : Matrix ι ι ℂ, rows e (p * Y) = leftEight 2 * rows e Y := by
  intro Y
  have he : B*(B⁻¹*Y) = Y := B.mul_nonsing_inv_cancel_left Y (B.isUnit_iff_isUnit_det.mp hb)
  rw [← he,← Matrix.mul_assoc,rows_mul,h,Matrix.mul_assoc,rows_mul e B]

omit [DecidableEq ι] in
theorem conjugate {e : Fin 3 → ι} {p q : Matrix ι ι ℂ} (hq : q = p.map conj)
    (h : ∀ Y : Matrix ι ι ℂ, rows e (p * Y) = leftEight 2 * rows e Y) :
    ∀ Y : Matrix ι ι ℂ, rows e (q * Y) = (leftEight 2).map conj * rows e Y := by
  intro Y
  have hr (A : Matrix ι ι ℂ) : (rows e A).map conj = rows e (A.map conj) := rfl
  have he : (Y.map conj).map conj = Y := by ext i j; simp
  have hc := congrArg (fun L : Matrix (Fin 3) ι ℂ => L.map conj) (h (Y.map conj))
  rw [hr,Matrix.map_mul,Matrix.map_mul,hr,he,← hq] at hc
  exact hc

def act (B : Matrix ι ι ℂ) (i : ι) (g : G) (l : ι) : ℂ :=
  ((g.val : Matrix ι ι ℂ) * B) i l

theorem scale {e : Fin 3 → ι} {p : G} (B : Matrix ι ι ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℂ)
    (r : ∀ Y : Matrix ι ι ℂ, rows e ((p.val : Matrix ι ι ℂ) * Y) = A * rows e Y)
    (hal : A 0 0 = 256) (har : A 0 1 = 0) (hae : A 0 2 = 0)
    (hbl : A 1 0 = 224*a) (hbr : A 1 1 = 32) (hbe : A 1 2 = 0)
    (hcr : A 2 1 = 31*b) (hce : A 2 2 = 1) :
    Scale (act (G := G) B (e 0)) (act B (e 1)) (act B (e 2)) p a b (A 2 0) := by
  have eq (g : G) (l : ι) (m : Fin 3) :
      act B (e m) (p*g) l = A m 0 * act B (e 0) g l + A m 1 * act B (e 1) g l +
      A m 2 * act B (e 2) g l := by
    let Y := (g.val : Matrix ι ι ℂ) * B
    have f := congrArg (fun W : Matrix (Fin 3) ι ℂ => W m l) (r Y)
    rw [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one,← add_assoc] at f
    change (((p.val : Matrix ι ι ℂ) * (g.val : Matrix ι ι ℂ)) * B) (e m) l = _
    rw [Matrix.mul_assoc]
    exact f
  constructor <;> intro g l
  · rw [eq g l 0,hal,har,hae]; ring
  · rw [eq g l 1,hbl,hbr,hbe]; ring
  · rw [eq g l 2,hcr,hce]; ring


theorem act_one (B : Matrix ι ι ℂ) (i l : ι) : act B i (1 : G) l = B i l := by
  change ((1 : Matrix ι ι ℂ) * B) i l = _
  rw [Matrix.one_mul]

theorem translate {e : Fin 3 → ι} {B : Matrix ι ι ℂ} (hb : IsUnit B)
    (ht : B (e 0) (e 0) = (tau : ℂ)^8)
    (p q : G) (hq : (q.val : Matrix ι ι ℂ) = (p.val : Matrix ι ι ℂ).map conj)
    (h : rows e ((p.val : Matrix ι ι ℂ)*B) = leftEight 2 * rows e B) :
    ∃ w : G, (∀ l, act B (e 0) w l = B (e 0) l) ∧
      (∀ l, act B (e 1) w l = B (e 1) l) ∧
      act B (e 2) w (e 0) - B (e 2) (e 0) = 20832 * (zetaThree:ℂ) * (zetaFive:ℂ) := by
  have U := scale (e := e) (p := p) B (leftEight 2) (ratio zetaThree 3) (ratio zetaFive 5)
    (cancel_right hb h) (by norm_num [leftEight]) (by simp [leftEight]) (by simp [leftEight])
    (by norm_num [leftEight]) (by norm_num [leftEight]) (by simp [leftEight])
    (by norm_num [leftEight]) (by simp [leftEight])
  have V := scale (e := e) (p := q) B ((leftEight 2).map conj)
    (conj (ratio zetaThree 3)) (conj (ratio zetaFive 5))
    (conjugate hq (cancel_right hb h)) (by norm_num [leftEight,map_ofNat]) (by simp [leftEight])
    (by simp [leftEight]) (by norm_num [leftEight,map_ofNat]) (by norm_num [leftEight,map_ofNat])
    (by simp [leftEight]) (by change conj (((2:ℂ)^5-1)*ratio zetaFive 5) = _; rw [map_mul,map_sub,map_pow,map_ofNat,map_one]; norm_num) (by simp [leftEight])
  obtain ⟨w,h₁,h₂,h₃⟩ := central U V
  simp only [act_one] at h₁ h₂ h₃
  exact ⟨w,h₁,h₂,by rw [h₃,ht,single_displacement]⟩

end LocalEight
open LocalEight
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

structure EightBlock where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  B : Matrix ix ix ℂ
  G : Subgroup (Matrix ix ix ℂ)ˣ
  O : MatrixOrbit k B G
  effective : ∀ l, flat B l ∈ P
  e : Fin 3 ↪ ix
  triangular : ThreeRows B (e 0) (e 1) (e 2)
  block : B.submatrix e e = blockEight
  p : G
  q : G
  bar : (q.val : Matrix ix ix ℂ) = (p.val : Matrix ix ix ℂ).map conj
  hodge : rows e ((p.val : Matrix ix ix ℂ) * B) = leftEight 2 * rows e B

attribute [instance] EightBlock.fin EightBlock.dec

theorem EightBlock.shift (F : EightBlock) : Shift k (flat F.B) (cornerEight : ℂ) := by
  have he (a b : Fin 3) : F.B (F.e a) (F.e b) = blockEight a b :=
    congrArg (fun L : Matrix (Fin 3) (Fin 3) ℂ => L a b) F.block
  have ht : F.B (F.e 0) (F.e 0) = (tau:ℂ)^8 := he 0 0
  have hm : F.B (F.e 1) (F.e 1) = (tau:ℂ)^5 := he 1 1
  have hz : F.B (F.e 2) (F.e 0) = (cornerEight:ℂ) := he 2 0
  obtain ⟨w,h₁,h₂,h₃⟩ := translate (e := F.e) F.O.unit ht F.p F.q F.bar F.hodge
  rw [← hz]
  apply triple_shift F.O F.triangular (F.e.injective.ne (by decide))
    (F.e.injective.ne (by decide)) (F.e.injective.ne (by decide))
    (ht.symm ▸ pow_ne_zero 8 tau_cne) (hm.symm ▸ pow_ne_zero 5 tau_cne)
    w.val w.property h₁ h₂
  exact sub_ne_zero.mp (h₃.symm ▸ single_displacement_ne)

def EightCover : Prop :=
  ∀ a b c : P, ∃ F : EightBlock, ∀ z ∈ ({a,b,c} : Set P),
    (z : ℂ) ∈ Algebra.adjoin k (Set.range (flat F.B))

theorem EightCover.windows (h : EightCover) : Windows k cornerEight := by
  intro a b c
  obtain ⟨F,hF⟩ := h a b c
  exact ⟨F.ix × F.ix,inferInstance,inferInstance,liftTuple P (flat F.B) F.effective,
    lift_mem F.effective (hF a (by simp)),lift_mem F.effective (hF b (by simp)),
    lift_mem F.effective (hF c (by simp)),lift_shift F.effective F.shift⟩

theorem zeta35_prime_block (h : EightCover) : Prime zeta35 := by
  have hu : IsUnit (algebraMap k P (-(5:k)⁻¹)) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : -(5:k)⁻¹ ≠ 0)).map (algebraMap k P)
  exact (associated_unit_mul_left zeta35 _ hu).prime h.windows.prime

end PeriodFactor.Numbers
