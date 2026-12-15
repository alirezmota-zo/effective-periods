import PeriodFactor.WeightedCover
import PeriodFactor.RightMatrix

/-!
# Finite scaling from a diagonalizable action on the left

The distinguished entry is repeated as a redundant coordinate. Its new
copy has its own one-dimensional weight space. The original matrix can
therefore use any diagonalizing basis, including one that mixes the Tate
line with other directions of the same weight. The extra linear relation
on the copy is preserved because the distinguished row doubles.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
open scoped Kronecker Matrix

variable {k K ι J : Type*} [Field k] [Field K] [Algebra k K]

/-- Repeat one entry without deleting it from the underlying tuple. -/
def duplicate (b : J → K) (i : J) : Option J → K := fun j => j.elim (b i) b

private def extendBlock (d : K) (M : Matrix J J K) : Matrix (Option J) (Option J) K :=
  Matrix.of fun i j => i.elim (j.elim d fun _ => 0) (fun a => j.elim 0 (M a))

private theorem extendBlock_mul [Fintype J] (d e : K) (M N : Matrix J J K) :
    extendBlock d M * extendBlock e N = extendBlock (d*e) (M*N) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply,Fintype.sum_option,extendBlock]

private theorem extendBlock_one [DecidableEq J] :
    extendBlock 1 (1 : Matrix J J K) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [extendBlock, Matrix.one_apply]

private theorem copy_eq {b : J → K} {i : J} {q : Option J → k}
    (hq : Point (duplicate b i) q) : q none = q (some i) := by
  have he := hq (X none - X (some i)) (by simp [duplicate])
  simpa only [map_sub,aeval_X,sub_eq_zero] using he

private theorem point_drop {b : J → K} {i : J} {q : Option J → k}
    (hq : Point (duplicate b i) q) : Point b (q ∘ some) := by
  intro p hp
  have he := hq (rename some p) (by rw [aeval_rename]; exact hp)
  rwa [aeval_rename] at he

private theorem copy_relations {b v : J → K} (i : J)
    (h : ∀ p : MvPolynomial J k, aeval b p = 0 → aeval v p = 0)
    (p : MvPolynomial (Option J) k) (hp : aeval (duplicate b i) p = 0) :
    aeval (duplicate v i) p = 0 := by
  let f := fun j : Option J => j.elim i id
  have he (z : J → K) : z ∘ f = duplicate z i := by
    funext j
    cases j <;> rfl
  have eq := h (rename f p) (by rw [aeval_rename,he]; exact hp)
  rwa [aeval_rename,he] at eq

variable [Fintype ι] [DecidableEq ι]

private def leftBlock (d : K) (L : Matrix ι ι K) :=
  extendBlock d (Lᵀ ⊗ₖ (1 : Matrix ι ι K))

private theorem leftBlock_mul (d e : K) (L N : Matrix ι ι K) :
    leftBlock d L * leftBlock e N = leftBlock (d*e) (N*L) := by
  rw [leftBlock,leftBlock,leftBlock,extendBlock_mul,← Matrix.mul_kronecker_mul,
      Matrix.transpose_mul,one_mul]

private theorem copy_move (L : Matrix ι ι K) (i : ι)
    (hi : ∀ l, L i l = if l = i then 2 else 0)
    (q : Option (ι × ι) → k) (hq : q none = q (some (i,i))) :
    moveOver (fun j => algebraMap k K (q j)) (leftBlock 2 L) =
      duplicate (flat (L * (Matrix.of fun a j => q (some (a,j))).map (algebraMap k K))) (i,i) := by
  funext j
  rcases j with _ | ⟨a,l⟩
  · simp [moveOver,Fintype.sum_option,leftBlock,extendBlock,duplicate,flat,
      Matrix.mul_apply,hi,ite_mul,hq,mul_comm]
  · simp only [moveOver,Fintype.sum_option,leftBlock,extendBlock,Matrix.of_apply,
      Option.elim_none,Option.elim_some,Algebra.algebraMap_self,RingHom.id_apply,
      mul_zero,zero_add,Fintype.sum_prod_type,duplicate,flat,Matrix.mul_apply]
    simp [Matrix.one_apply,mul_comm]

/-- An arbitrary diagonalization of the left motion suffices. -/
theorem left_doubles (B L P R : Matrix ι ι K) (w : ι → ℕ) (i : ι)
    (hinv : P*R = 1) (he : ∀ j l, (R*L) j l = (2 : K)^(w j) * R j l)
    (hi : ∀ l, L i l = if l = i then 2 else 0)
    (hp : ∀ Q : Matrix ι ι k, Point (flat B) (flat Q) →
      ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
        aeval (flat (L * Q.map (algebraMap k K))) p = 0) :
    Doubles k (duplicate (flat B) (i,i)) none := by
  refine ⟨leftBlock 2 L,leftBlock 1 R,leftBlock 1 P,
    fun j => j.elim 1 (fun l => w l.1),?_,?_,?_,rfl,?_⟩
  · rw [leftBlock_mul,hinv,one_mul,leftBlock,Matrix.transpose_one,
        Matrix.one_kronecker_one,extendBlock_one]
  · intro a j
    rw [leftBlock_mul]
    cases a <;> cases j <;>
      simp [leftBlock,extendBlock,-Matrix.transpose_mul,he,mul_comm,mul_left_comm,mul_assoc]
  · intro a
    cases a <;> simp [leftBlock,extendBlock]
  · intro q hq p h
    rw [copy_move L i hi q (copy_eq hq)]
    exact copy_relations _ (hp (Matrix.of fun a j => q (some (a,j))) (point_drop hq)) p h

/-- A finite matrix presentation with one left motion. All matrix entries
and eigenvectors may be taken in the overfield. Only entries of B are
required to belong to A. -/
def LeftScales (A : Subalgebra k K) (τ : A) : Prop :=
  ∀ s : Finset A, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (B L P R : Matrix ι ι K) (w : ι → ℕ) (i : ι),
    (∀ j l, B j l ∈ A) ∧
    (∀ z ∈ s, (z : K) ∈ Algebra.adjoin k (Set.range (flat B))) ∧
    B i i = (τ : K) ∧ P*R = 1 ∧
    (∀ j l, (R*L) j l = (2 : K)^(w j) * R j l) ∧
    (∀ l, L i l = if l = i then 2 else 0) ∧
    (∀ Q : Matrix ι ι k, Point (flat B) (flat Q) →
      ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
        aeval (flat (L * Q.map (algebraMap k K))) p = 0)

theorem LeftScales.weighted {A : Subalgebra k K} {τ : A} (H : LeftScales A τ) :
    WeightedCover A τ := by
  intro s
  obtain ⟨ι,fi,di,B,L,P,R,w,i,hB,hs,hτ,hinv,he,hi,hp⟩ := H s
  refine ⟨Option (ι × ι),inferInstance,inferInstance,duplicate (flat B) (i,i),none,?_,?_,
    hτ,left_doubles B L P R w i hinv he hi hp⟩
  · rintro (_ | ⟨a,l⟩)
    · exact hB i i
    · exact hB a l
  · intro z hz
    refine Algebra.adjoin_mono ?_ (hs z hz)
    rintro _ ⟨j,rfl⟩
    exact ⟨some j,rfl⟩

theorem LeftScales.scales [IsAlgClosed k] {A : Subalgebra k K} {τ : A} (H : LeftScales A τ) :
    Scales k τ := H.weighted.scales

end PeriodFactor.FiniteMotion
