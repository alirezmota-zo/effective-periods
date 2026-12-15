import PeriodFactor.TripleShift
import PeriodFactor.JointThree

/-! # Ternary closure at algebraic points supplies a central displacement -/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι]

private theorem right_eval_ring (B : Matrix ι ι K) (T : Matrix ι ι k)
    (p : MvPolynomial (ι × ι) k) :
    aeval (flat B) (aeval (fun ij : ι × ι => ∑ j, X (ij.1,j) * C (T j ij.2)) p) =
      aeval (flat (B * T.map (algebraMap k K))) p := by
  rw [comp_aeval_apply]
  have e : (fun ij : ι × ι => aeval (R := k) (flat B)
        (∑ j, X (ij.1,j) * C (T j ij.2))) = flat (B * T.map (algebraMap k K)) := by
    funext ⟨i,l⟩
    simp [flat,Matrix.mul_apply]
  rw [e]

variable [DecidableEq ι] {i m j : ι} {B : Matrix ι ι K}

theorem Ternary.point (h : Ternary k B) {Q R S : Matrix ι ι k}
    (hq : Point (flat B) (flat Q)) (hr : Point (flat B) (flat R))
    (hs : Point (flat B) (flat S)) (uq : IsUnit Q) (ur : IsUnit R) :
    Point (flat B) (flat (S * (Q⁻¹ * R))) := by
  intro p hp
  let T := Q⁻¹ * R
  have t : T.map (algebraMap k k) = T := by ext; simp
  rw [← show S * T.map (algebraMap k k) = S * (Q⁻¹ * R) by rw [t],
    ← right_eval_ring]
  apply hs
  rw [right_eval_ring]
  exact h Q R hq hr uq ur p hp

private theorem ThreeRows.top_entry (h : ThreeRows B i m j)
    (M : Matrix ι ι K) (a : ι) : (B * M) i a = B i i * M i a := by
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [h.1 l]
  simp [ite_mul]

private theorem ThreeRows.second_entry (h : ThreeRows B i m j) (him : i ≠ m)
    (M : Matrix ι ι K) (a : ι) : (B * M) m a = B m i * M i a + B m m * M m a := by
  have e (l) : B m l = (if l = i then B m i else 0) + (if l = m then B m m else 0) := by
    rw [h.2.1 l]
    by_cases hl : l = i
    · subst l; simp [him]
    simp [hl]
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [e l, add_mul]
  rw [Finset.sum_add_distrib]
  simp [ite_mul]

private theorem ThreeRows.bottom_entry (h : ThreeRows B i m j)
    (him : i ≠ m) (hji : j ≠ i) (hjm : j ≠ m) (M : Matrix ι ι K) (a : ι) :
    (B * M) j a = B j i * M i a + B j m * M m a + M j a := by
  have e (l) : B j l = (if l = i then B j i else 0) +
      (if l = m then B j m else 0) + (if l = j then 1 else 0) := by
    rw [h.2.2 l]
    by_cases hi : l = i
    · subst l; simp [him, hji.symm]
    by_cases hm : l = m
    · subst l; simp [hi, hjm.symm]
    simp [hi, hm]
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [e l, add_mul, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [ite_mul]


/-- Reversing the products changes the corner while preserving the first two rows. -/
theorem ThreeRows.swap {Q R S : Matrix ι ι k}
    (q : ThreeRows Q i m j) (r : ThreeRows R i m j) (s : ThreeRows S i m j)
    (uq : IsUnit Q) (him : i ≠ m) (hji : j ≠ i) (hjm : j ≠ m)
    (ri : R i i = Q i i) (rx : R m i ≠ Q m i)
    (si : S i i = Q i i) (sm : S m m = Q m m) (sx : S m i = Q m i)
    (sy : S j m ≠ Q j m) :
    (∀ l, (S * (Q⁻¹ * R)) i l = (R * (Q⁻¹ * S)) i l) ∧
    (∀ l, (S * (Q⁻¹ * R)) m l = (R * (Q⁻¹ * S)) m l) ∧
    (S * (Q⁻¹ * R)) j i ≠ (R * (Q⁻¹ * S)) j i := by
  obtain ⟨qi,qm⟩ := q.pivots uq him
  let M := Q⁻¹ * R
  let N := Q⁻¹ * S
  have e : Q * M = R := Q.mul_nonsing_inv_cancel_left R (Q.isUnit_iff_isUnit_det.mp uq)
  have f : Q * N = S := Q.mul_nonsing_inv_cancel_left S (Q.isUnit_iff_isUnit_det.mp uq)
  have a (l) : N i l = if l = i then 1 else 0 := by
    apply mul_left_cancel₀ qi
    rw [← q.top_entry,f,s.1 l,si,mul_ite,mul_one,mul_zero]
  have b (l) : N m l = if l = m then 1 else 0 := by
    apply mul_left_cancel₀ qm
    apply add_left_cancel (a := Q m i * N i l)
    rw [← q.second_entry him,f,s.2.1 l,sx,sm,a]
    by_cases li : l = i
    · subst l; simp [him]
    simp [li,mul_ite]
  have c : M i i = 1 := by
    apply mul_left_cancel₀ qi
    rw [← q.top_entry,e,ri,mul_one]
  have d : M m i ≠ 0 := by
    intro hz
    have u := q.second_entry him M i
    rw [e,c,hz,mul_zero,add_zero,mul_one] at u
    exact rx u
  change (∀ l, (S * M) i l = (R * N) i l) ∧
    (∀ l, (S * M) m l = (R * N) m l) ∧ (S * M) j i ≠ (R * N) j i
  refine ⟨fun l => ?_,fun l => ?_,?_⟩
  · rw [s.top_entry,si,← q.top_entry,e,r.top_entry,a,mul_ite,mul_one,mul_zero]
    exact r.1 l
  · rw [s.second_entry him,sx,sm,← q.second_entry him,e,r.second_entry him,a,b]
    by_cases li : l = i
    · subst l; rw [r.2.1 i]; simp [him]
    rw [r.2.1 l]
    simp [li,mul_ite]
  · have u := q.bottom_entry him hji hjm M i
    have v := q.bottom_entry him hji hjm N i
    rw [e,c,mul_one] at u
    rw [f,a,b,if_pos rfl,if_neg him,mul_one,mul_zero,add_zero] at v
    rw [s.bottom_entry him hji hjm,r.bottom_entry him hji hjm,c,a,b,if_pos rfl,
      if_neg him,mul_one,mul_one,mul_zero,add_zero,v,u]
    intro he
    apply sy
    apply mul_right_cancel₀ d
    linear_combination he

theorem Ternary.corner [IsAlgClosed k] (O : Ternary k B)
    (hu : IsUnit B) (h : ThreeRows B i m j) (him : i ≠ m) (hji : j ≠ i) (hjm : j ≠ m)
    (σ η : K ≃ₐ[k] K)
    (s1 : σ (B i i) = B i i) (s2 : σ (B m m) = B m m) (s3 : σ (B m i) ≠ B m i)
    (t1 : η (B i i) = B i i) (t2 : η (B m m) = B m m) (t3 : η (B m i) = B m i)
    (t4 : η (B j m) ≠ B j m) : Shift k (flat B) (B j i) := by
  obtain ⟨Q,R,S,hq,hr,hs,uq,ur,us,ri,_,rx,si,sm,sx,sy⟩ :=
    joint_three k hu σ η s1 s2 s3 t1 t2 t3 t4
  let U := R * (Q⁻¹ * S)
  let V := S * (Q⁻¹ * R)
  have u : Point (flat B) (flat U) := O.point hq hs hr uq us
  have v : Point (flat B) (flat V) := O.point hq hr hs uq ur
  have inv := Matrix.isUnit_nonsing_inv_iff.mpr uq
  have uu : IsUnit U := ur.mul (inv.mul us)
  have uv : IsUnit V := us.mul (inv.mul ur)
  obtain ⟨h1,h2,h3⟩ := (h.point hq).swap (h.point hr) (h.point hs)
    uq him hji hjm ri rx si sm sx sy
  obtain ⟨L,hL,e⟩ := right_matrix B (U⁻¹ * V) ((Matrix.isUnit_nonsing_inv_iff.mpr uu).mul uv)
  refine ⟨L,X (j,i),V j i - U j i,hL,?_,aeval_X _ _,sub_ne_zero.mpr h3,?_⟩
  · intro p hp
    rw [e]
    exact O U V u v uu uv p hp
  · rw [aeval_X,e]
    exact h.motion_of_unit (R := V) u uu him hji hjm h1 h2
end PeriodFactor.FiniteMotion
