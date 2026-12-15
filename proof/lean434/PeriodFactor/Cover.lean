import PeriodFactor.Ternary

/-!
# Prime elements from triangular blocks in a finite matrix cover

This theorem is about a subalgebra of a field. It takes the matrices
over the field itself, with entries in the original subalgebra.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    {A : Subalgebra k K} {b : ι → K}

def liftTuple (A : Subalgebra k K) (b : ι → K) (hb : ∀ i, b i ∈ A) (i : ι) : A :=
  ⟨b i, hb i⟩

theorem lift_aeval (hb : ∀ i, b i ∈ A) (p : MvPolynomial ι k) :
    A.val (aeval (liftTuple A b hb) p) = aeval b p := by
  rw [comp_aeval_apply]
  rfl

theorem lift_mem (hb : ∀ i, b i ∈ A) {a : A} (h : (a : K) ∈ Algebra.adjoin k (Set.range b)) :
    a ∈ Algebra.adjoin k (Set.range (liftTuple A b hb)) := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h ⊢
  obtain ⟨p,hp⟩ := h
  exact ⟨p,Subtype.ext ((lift_aeval hb p).trans hp)⟩

theorem lift_shift [Fintype ι] [DecidableEq ι] (hb : ∀ i, b i ∈ A) {y : A}
    (h : Shift k b (y : K)) : Shift k (liftTuple A b hb) y := by
  obtain ⟨M,p,d,hu,hr,hp,hd,he⟩ := h
  have moved (r : MvPolynomial ι k) :
      A.val (aeval (move (liftTuple A b hb) M) r) = aeval (move b M) r := by
    rw [comp_aeval_apply]
    simp only [move,map_sum,map_mul,AlgHom.commutes]
    rfl
  refine ⟨M,p,d,hu,?_,Subtype.ext ((lift_aeval hb p).trans hp),hd,?_⟩
  · intro r ez
    have er := hr r (by rw [← lift_aeval hb,ez,map_zero])
    exact Subtype.ext ((moved r).trans er)
  · exact Subtype.ext ((moved p).trans he)

def Cover (A : Subalgebra k K) (t y : A) : Prop :=
  ∀ a c e : A, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (B : Matrix ι ι K) (i j : ι),
    IsUnit B ∧ i ≠ j ∧ TwoRows B i j ∧ B i i = (t : K) ∧ B j i = (y : K) ∧
    (∀ l, flat B l ∈ A) ∧ (a : K) ∈ Algebra.adjoin k (Set.range (flat B)) ∧
    (c : K) ∈ Algebra.adjoin k (Set.range (flat B)) ∧
    (e : K) ∈ Algebra.adjoin k (Set.range (flat B)) ∧ Ternary k B

variable [IsAlgClosed k] {t y : A}

theorem Cover.windows (H : Cover A t y) (hf : AffineFree k (t : K) (y : K)) :
    Windows k y := by
  intro a c e
  obtain ⟨ι,fi,di,B,i,j,hu,hne,hr,ht,hy,hb,ha,hc,he,htr⟩ := H a c e
  refine ⟨ι × ι,inferInstance,inferInstance,liftTuple A (flat B) hb,lift_mem hb ha,lift_mem hb hc,
    lift_mem hb he,lift_shift hb ?_⟩
  rw [← hy]
  exact ternary_shift hu hne hr htr (by rwa [ht,hy])

theorem Cover.prime [CharZero k] [CharZero K] (H : Cover A t y)
    (hf : AffineFree k (t : K) (y : K)) : Prime y :=
  (H.windows hf).prime

end PeriodFactor.FiniteMotion

