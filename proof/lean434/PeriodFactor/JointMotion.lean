import PeriodFactor.Deform

/-!
# Composing polynomial motions without commuting matrices

A finite set of one-coordinate motions gives a simultaneous section.
At each step the previously constructed section acts on the coefficients
of the next polynomial and a fresh indeterminate supplies the displacement.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]
  [DecidableEq σ] {y : σ → A}

def Axis (k : Type*) [Field k] {A σ : Type*} [CommRing A] [Algebra k A]
    [DecidableEq σ] (y : σ → A) (i : σ) : Prop :=
  ∃ F : A →ₐ[k] Polynomial A, (∀ a, (F a).eval 0 = a) ∧
    ∀ j, F (y j) = Polynomial.C (y j) + if j = i then Polynomial.X else 0

def substitute (G : A →ₐ[k] MvPolynomial σ A) (z : MvPolynomial σ A) :
    Polynomial A →ₐ[k] MvPolynomial σ A where
  toRingHom := Polynomial.eval₂RingHom G.toRingHom z
  commutes' c := by
    rw [Polynomial.algebraMap_apply]
    exact (Polynomial.eval₂_C G.toRingHom z).trans (G.commutes c)

omit [DecidableEq σ] in
theorem sub_C (G : A →ₐ[k] MvPolynomial σ A) (z : MvPolynomial σ A) (a : A) :
    substitute G z (Polynomial.C a) = G a :=
  Polynomial.eval₂_C _ _

omit [DecidableEq σ] in
theorem sub_X (G : A →ₐ[k] MvPolynomial σ A) (z : MvPolynomial σ A) :
    substitute G z Polynomial.X = z :=
  Polynomial.eval₂_X _ _

theorem partial_section (H : ∀ i, Axis k y i) (s : Finset σ) :
    ∃ G : A →ₐ[k] MvPolynomial σ A, (∀ a, eval y (G a) = a) ∧
      ∀ i, G (y i) = if i ∈ s then X i else C (y i) := by
  induction s using Finset.induction_on with
  | empty =>
    let G : A →ₐ[k] MvPolynomial σ A := { toRingHom := C, commutes' := fun _ => rfl }
    refine ⟨G, fun a => eval_C a, fun i => ?_⟩
    rw [if_neg (Finset.notMem_empty i)]
    rfl
  | insert i s hi ih =>
    obtain ⟨G,hG,hy⟩ := ih
    obtain ⟨F,hF,h⟩ := H i
    let z : MvPolynomial σ A := X i - C (y i)
    have pull : (eval y).comp (substitute G z).toRingHom = Polynomial.evalRingHom 0 := by
      apply Polynomial.ringHom_ext
      · intro a
        change eval y (substitute G z (Polynomial.C a)) = Polynomial.eval 0 (Polynomial.C a)
        rw [sub_C,hG,Polynomial.eval_C]
      · change eval y (substitute G z Polynomial.X) = Polynomial.eval 0 Polynomial.X
        rw [sub_X,Polynomial.eval_X]
        simp [z]
    refine ⟨(substitute G z).comp F,fun a => ?_,fun j => ?_⟩
    · exact (DFunLike.congr_fun pull (F a)).trans (hF a)
    · rw [AlgHom.comp_apply,h,map_add,sub_C,hy]
      by_cases e : j = i
      · subst j
        simp [hi,sub_X,z]
      · simp [e]

/-- A presentation together with one matrix per selected coordinate.
The matrix for one coordinate must leave the other coordinates fixed. -/
def Stage (k : Type*) [Field k] {A σ : Type*} [CommRing A] [Algebra k A]
    [DecidableEq σ] (y : σ → A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : ι → A) (p : σ → MvPolynomial ι k),
    Function.Surjective (aeval b : MvPolynomial ι k → A) ∧
    (∀ j, aeval b (p j) = y j) ∧
    ∀ i : σ, ∃ M : Matrix ι ι k, IsUnit M ∧ Preserves b M ∧
      ∀ j, aeval (move b M) (p j) = y j + if j = i then 1 else 0

theorem Stage.axes [IsAlgClosed k] [CharZero k] [IsDomain A] [CharZero A]
    (H : Stage k y) (i : σ) : Axis k y i := by
  classical
  obtain ⟨ι,fi,di,b,p,hb,hp,m⟩ := H
  obtain ⟨M,hM,hr,ht⟩ := m i
  obtain ⟨F,hF,h⟩ := deform hM hr hb
  refine ⟨F,hF,fun j => ?_⟩
  have e := h (p j) (if j = i then 1 else 0) (by
    rw [ht,hp]; split <;> simp)
  rw [hp] at e
  split <;> rename_i hji <;> simpa [hji] using e

end PeriodFactor.FiniteMotion

