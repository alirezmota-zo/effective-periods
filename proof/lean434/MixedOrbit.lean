import MixedRows
import ReflectionPoint
import PeriodFactor.ConjugateEntry

/-! # Simultaneous mixed rows from comparison orbits

The diagonal of the comparison belongs to the right group. Specializing
this action at an invertible algebraic point with nonzero diagonal gives
a second point with diagonal one. Rescaling the inverse of that point
uses only nonnegative powers of the Tate period.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Matrix Moving FiniteMotion MvPolynomial
open NumericalBridge NumericalBridge.EulerGap NumericalBridge.ReflectionPoint

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

namespace MixedOrbit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ}
    {N : Matrix ι ι ℂ} {G : Subgroup (Matrix ι ι ℂ)ˣ}

def D (w : ι → ℕ) : Matrix ι ι ℂ := diagonal fun i => (tau:ℂ)^w i

private theorem regular (O : MatrixOrbit k (D w * N) G) (hn : Shape w N) :
    ∃ L : Matrix ι ι k, Point (flat (D w * N)) (flat L) ∧ IsUnit L ∧ ∀ i, L i i ≠ 0 := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  let p : MvPolynomial (ι × ι) k := detPoly ι k * ∏ i, X (i,i)
  have hp : aeval (flat (D w * N)) p ≠ 0 := by
    rw [show p = _ from rfl,map_mul,FiniteMotion.eval_det,map_prod]
    refine mul_ne_zero (((D w * N).isUnit_iff_isUnit_det.mp O.unit).ne_zero) ?_
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [aeval_X,flat,D,diagonal_mul,hn.diag,mul_one]
    exact pow_ne_zero _ (fun e => tau_ne_zero (Subtype.ext e))
  obtain ⟨b,hb,he⟩ := exists_point p hp
  unfold p at he
  rw [map_mul,FiniteMotion.eval_det,map_prod] at he
  refine ⟨restore b,hb,(restore b).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul he)),fun i => ?_⟩
  have z := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he) i (Finset.mem_univ i)
  rw [aeval_X] at z
  exact z

private theorem diagonal_point (hn : Shape w N) {L : Matrix ι ι k}
    (hl : Point (flat (D w * N)) (flat L)) :
    let R := diagonal fun i => L i i
    Point (DenseEuler.pair (D w) (D w)) (DenseEuler.pair R R) := by
  let z : (ι × ι) ⊕ (ι × ι) → MvPolynomial (ι × ι) k :=
    DenseEuler.pair (diagonal fun i => X (i,i)) (diagonal fun i => X (i,i))
  have ev {K : Type} [Field K] [Algebra k K] (B : Matrix ι ι K) :
      let M := diagonal fun i => B i i
      (fun i => aeval (flat B) (z i)) = DenseEuler.pair M M := by
    funext i
    rcases i with (⟨a,b⟩|⟨a,b⟩) <;> by_cases h : a = b <;>
      simp [z,DenseEuler.pair,diagonal_apply,h,flat]
  have e : diagonal (fun i => (D w * N) i i) = D w := by
    simp [D,hn.diag]
  dsimp only
  intro p hp
  have h := hl (aeval z p) (by rw [comp_aeval_apply,ev,e]; exact hp)
  rw [comp_aeval_apply,ev] at h
  exact h

theorem normalized (O : MatrixOrbit k (D w * N) G) (hn : Shape w N)
    (hd : Right (D w * N) G (D w)) :
    ∃ Q : Matrix ι ι k, IsUnit Q ∧ Shape w Q ∧
      ∃ g ∈ G, (g : Matrix ι ι ℂ) * (D w * N) = Q.map (algebraMap k ℂ) := by
  obtain ⟨L,hl,ul,nl⟩ := regular O hn
  let R := diagonal fun i => L i i
  let Z := diagonal fun i => (L i i)⁻¹
  have rz : R*Z = 1 := by
    unfold R Z
    rw [diagonal_mul_diagonal]
    simp [nl]
  have ur := IsUnit.of_mul_eq_one Z rz
  have uz := IsUnit.of_mul_eq_one_right R rz
  obtain ⟨a,ha,ea⟩ := O.lift L hl ul
  obtain ⟨b,hb,eb⟩ := specialize O hd ur (diagonal_point hn hl)
  refine ⟨L*Z,ul.mul uz,⟨?_,?_⟩,a*b⁻¹,G.mul_mem ha (G.inv_mem hb),?_⟩
  · intro i
    rw [show Z = diagonal (fun i => (L i i)⁻¹) from rfl,mul_diagonal,mul_inv_cancel₀ (nl i)]
  · intro i j hne hw
    have hz := hl (X (i,j)) (by
      rw [aeval_X,flat,D,diagonal_mul,hn.zero _ _ hne hw,mul_zero])
    rw [aeval_X,flat] at hz
    rw [show Z = diagonal (fun i => (L i i)⁻¹) from rfl,mul_diagonal,hz,zero_mul]
  · have e : (↑(b⁻¹) : Matrix ι ι ℂ) * (D w * N) =
        (D w * N) * Z.map (algebraMap k ℂ) := by
      have h := congrArg (fun M => M * Z.map (algebraMap k ℂ)) eb
      try dsimp only at h
      rw [Matrix.mul_assoc (D w * N),← Matrix.map_mul,rz,Matrix.map_one _ (map_zero _)
        (map_one _),Matrix.mul_one] at h
      exact (congrArg (fun M => (↑(b⁻¹) : Matrix ι ι ℂ) * M) h.symm).trans
        (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul])
    rw [Units.val_mul,Matrix.mul_assoc,e,← Matrix.mul_assoc,ea,Matrix.map_mul]

theorem adjust (O : MatrixOrbit k (D w * N) G) (hn : Shape w N)
    (hd : Right (D w * N) G (D w)) (S : Subalgebra k ℂ) (ht : (tau:ℂ) ∈ S) :
    ∃ A : Matrix ι ι ℂ, Shape w A ∧ (∀ i j, A i j ∈ S) ∧
      Right (D w * N) G (A*N) ∧ IsUnit (A*N) := by
  obtain ⟨Q,uQ,sh,L,hL,eL⟩ := normalized O hn hd
  obtain ⟨H,hH,eH⟩ := hd
  have u := Q.isUnit_iff_isUnit_det.mp uQ
  obtain ⟨z,d⟩ := inverse_shape (w := w) sh.zero sh.diag (Q.nonsing_inv_mul u)
  let A : Matrix ι ι ℂ := fun i j =>
    algebraMap k ℂ (Q⁻¹ i j) * (tau:ℂ)^(w j - w i)
  have ea : D w * A = (Q⁻¹).map (algebraMap k ℂ) * D w := by
    ext i j
    rw [D,diagonal_mul,mul_diagonal,Matrix.map_apply]
    unfold A
    rcases le_or_gt (w i) (w j) with h|h
    · rw [mul_left_comm,← pow_add,Nat.add_sub_of_le h]
    · have ne : i ≠ j := by intro e; subst j; omega
      rw [z _ _ ne h.le,map_zero,zero_mul,mul_zero,zero_mul]
  have c : Q.map (algebraMap k ℂ) * (D w * A) = D w := by
    rw [ea,← Matrix.mul_assoc,← Matrix.map_mul,Q.mul_nonsing_inv u,
      Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul]
  let B := D w * N
  have eq : (↑(L*H) : Matrix ι ι ℂ) * B * (A*N) = B := by
    unfold B
    rw [Units.val_mul,Matrix.mul_assoc (L : Matrix ι ι ℂ),eH,
      ← Matrix.mul_assoc (L : Matrix ι ι ℂ),eL,Matrix.mul_assoc,
      ← Matrix.mul_assoc (D w) A N,← Matrix.mul_assoc,c]
  refine ⟨A,⟨?_,?_⟩,?_,⟨(L*H)⁻¹,G.inv_mem (G.mul_mem hL hH),?_⟩,?_⟩
  · intro i
    simp [A,d]
  · intro i j h e
    simp [A,z i j h e]
  · exact fun i j => S.mul_mem (S.algebraMap_mem _) (S.pow_mem ht _)
  · exact (congrArg (fun M => (↑((L*H)⁻¹) : Matrix ι ι ℂ) * M) eq.symm).trans
      (by rw [← Matrix.mul_assoc _ _ (A*N),← Matrix.mul_assoc _ (↑(L*H) : Matrix ι ι ℂ) B,
        Units.inv_mul,Matrix.one_mul])
  · exact isUnit_of_mul_isUnit_right (eq.symm ▸ (show IsUnit B from O.unit) :
      IsUnit ((↑(L*H) : Matrix ι ι ℂ) * B * (A*N)))

end MixedOrbit

variable {I : Type} {F : I → P →ₐ[k] P} {base : I}
  {J : Type} {big : Bool} {s : ℕ} {x : J → P}

structure JointOrbit (F : I → P →ₐ[k] P) (base : I) (big : Bool) (s : ℕ) (x : J → P) where
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  N : Matrix ι ι ℂ
  w : ι → ℕ
  o : J → ι
  j : J → ι
  r : J → ι → P
  q : I → Matrix ι ι k
  v : I → Matrix ι ι k
  shn : Shape w N
  smallN : Below (lowerWeights {(tau:ℂ)} (raw big) s) w (s+1) N
  zero : ∀ a, w (o a) = 0
  gap : ∀ a, w (j a) = s+1
  value : ∀ a, r a (j a) = x a
  row : ∀ a l, (r a l:ℂ) = N (o a) l
  inside : ∀ a l, (r a l:ℂ) ∈ baseAlg big
  qv : ∀ i, q i * v i = 1
  vq : ∀ i, v i * q i = 1
  qb : q base = 1
  vb : v base = 1
  action : ∀ a, RowAction F (r a) q v w
  G : Subgroup (Matrix ι ι ℂ)ˣ
  orbit : MatrixOrbit k (MixedOrbit.D w * N) G
  scale : Right (MixedOrbit.D w * N) G (MixedOrbit.D w)
  lift : Lifts (MixedOrbit.D w * N) G q

attribute [instance] JointOrbit.finite JointOrbit.dec

def MixedOrbit (F : I → P →ₐ[k] P) (base : I) : Prop :=
  ∀ big s (J : Type) [Fintype J] (x : J → P), (∀ a, (x a:ℂ) ∈ raw big s) →
    Nonempty (JointOrbit F base big s x)

theorem JointOrbit.rows (R : JointOrbit F base big s x) : Nonempty (JointRows F base big s x) := by
  obtain ⟨A,sha,small,hr,u⟩ := MixedOrbit.adjust R.orbit R.shn R.scale
    (lowerWeights {(tau:ℂ)} (raw big) s) (Algebra.subset_adjoin (Or.inl rfl))
  have i := (A*R.N).isUnit_iff_isUnit_det.mp u
  refine ⟨⟨R.ι,A,R.N,(A*R.N)⁻¹,R.w,R.o,R.j,R.r,R.q,R.v,sha,R.shn,small,
    R.smallN,(A*R.N).nonsing_inv_mul i,R.zero,R.gap,R.value,R.row,R.inside,R.qv,R.vq,R.qb,
    R.vb,R.action,?_⟩⟩
  exact covers R.orbit hr ((A*R.N).mul_nonsing_inv i) R.vq R.lift

theorem MixedOrbit.rows (M : MixedOrbit F base) : MixedRows F base := by
  intro b n J _ x hx
  obtain ⟨R⟩ := M b n J x hx
  exact R.rows

end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.MixedOrbit.rows
