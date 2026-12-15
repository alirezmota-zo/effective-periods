import PeriodFactor.RightMatrix
import PeriodFactor.Automorphism
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Extending a finite linear motion to an automorphism

If an invertible change of coordinates respects polynomial relations of a tuple,
its inverse respects them too. The kernels of evaluation at successive iterates
form an ascending chain in a Noetherian polynomial ring. Pulling the first
stationary equality back by an inverse power gives equality at the first step.

The resulting automorphism of the generated subalgebra extends over the ambient
algebraically closed field by fixing a transcendence basis over that subalgebra.
No independence assumption on the entries is needed.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k L ι : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed L]

private theorem extend_motion (A : Subalgebra k L) (τ : A ≃ₐ[k] A) :
    ∃ σ : L ≃ₐ[k] L, ∀ a : A, σ a = τ a := by
  obtain ⟨s, ht⟩ := exists_isTranscendenceBasis A L
  let R := Algebra.adjoin A (Set.range ((↑) : s → L))
  letI : IsAlgClosure R L :=
    { isAlgClosed := inferInstance
      isAlgebraic := ht.isAlgebraic }
  let e : MvPolynomial s A ≃ₐ[A] R := ht.1.aevalEquiv
  let m := MvPolynomial.mapEquiv s τ.toRingEquiv
  let d : R ≃+* R := e.symm.toRingEquiv.trans (m.trans e.toRingEquiv)
  let σ : L ≃+* L := IsAlgClosure.equivOfEquiv L L d
  have hd (u : R) : σ (algebraMap R L u) = algebraMap R L (d u) :=
    IsAlgClosure.equivOfEquiv_algebraMap L L d u
  have h (a : A) : σ (algebraMap A L a) = algebraMap A L (τ a) := by
    have hm : m (algebraMap A (MvPolynomial s A) a) =
        algebraMap A (MvPolynomial s A) (τ a) := MvPolynomial.map_C _ _
    change σ (algebraMap R L (algebraMap A R a)) = algebraMap R L (algebraMap A R (τ a))
    rw [hd]
    change algebraMap R L (e (m (e.symm (algebraMap A R a)))) = _
    rw [e.symm.commutes, hm, e.commutes]
  have hσ (u : k) : σ (algebraMap k L u) = algebraMap k L u := by
    rw [IsScalarTower.algebraMap_apply k A L u, h, τ.commutes]
  exact ⟨AlgEquiv.ofRingEquiv hσ, h⟩

variable [Fintype ι] [DecidableEq ι]

omit [IsAlgClosed L] in
/-- An invertible motion preserving relations cannot introduce new relations. -/
theorem ker_move_eq {b : ι → L} {M : Matrix ι ι k}
    (hM : IsUnit M) (h : Preserves b M) :
    RingHom.ker (aeval (R := k) b) = RingHom.ker (aeval (R := k) (move b M)) := by
  let I (n : ℕ) := RingHom.ker (aeval (R := k) (move b (M ^ n)))
  have hm : Monotone I := by
    apply monotone_nat_of_le_succ
    intro n p hp
    change aeval (move b (M ^ n)) p = 0 at hp
    change aeval (move b (M ^ (n+1))) p = 0
    rw [pow_succ', move_mul, ← eval_move]
    apply h
    rw [eval_move]
    exact hp
  let J : ℕ →o Ideal (MvPolynomial ι k) := ⟨I,hm⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance J
  have he : I n = I (n+1) := hn _ (Nat.le_succ n)
  have hi : M ^ n * (M ^ n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((M ^ n).isUnit_iff_isUnit_det.mp (hM.pow n))
  refine le_antisymm (fun p hp => h p hp) ?_
  intro p hp
  change aeval (move b M) p = 0 at hp
  let q := aeval (move (X : ι → MvPolynomial ι k) (M ^ n)⁻¹) p
  have hq : q ∈ I n := by
    rw [he]
    change aeval (move b (M ^ (n+1))) q = 0
    unfold q
    rw [pow_succ',move_mul, eval_move, ← move_mul, hi, move_one]
    exact hp
  change aeval (move b (M ^ n)) q = 0 at hq
  unfold q at hq
  rw [eval_move, ← move_mul, hi, move_one] at hq
  exact hq

private theorem transport_eval {P : Type*} [CommRing P] [Algebra k P] (f g : P →ₐ[k] L)
    (he : RingHom.ker f = RingHom.ker g) (hr : g.range = f.range) :
    ∃ σ : L ≃ₐ[k] L, ∀ p : P, σ (f p) = g p := by
  let e := Ideal.quotientKerEquivRange f
  let d := Ideal.quotientKerEquivRange g
  let τ := e.symm.trans ((Ideal.quotientEquivAlgOfEq k he).trans
    (d.trans (Subalgebra.equivOfEq _ _ hr)))
  obtain ⟨σ, hσ⟩ := extend_motion f.range τ
  refine ⟨σ, fun p => ?_⟩
  have ht := hσ (e (Ideal.Quotient.mk _ p))
  unfold τ at ht
  rw [AlgEquiv.trans_apply, e.symm_apply_apply, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk] at ht
  exact ht

/-- Realize a relation-preserving invertible linear motion by a field automorphism. -/
theorem move_automorphism {b : ι → L} {M : Matrix ι ι k}
    (hM : IsUnit M) (h : Preserves b M) :
    ∃ σ : L ≃ₐ[k] L, ∀ i : ι, σ (b i) = move b M i := by
  have he : (aeval (R := k) (move b M)).range = (aeval (R := k) b).range := by
    apply le_antisymm
    · rintro y ⟨p, rfl⟩
      exact ⟨_, eval_move b M p⟩
    · rintro y ⟨p, rfl⟩
      refine ⟨_, (eval_move (move b M) M⁻¹ p).trans ?_⟩
      rw [← move_mul, Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hM), move_one]
      rfl
  obtain ⟨σ, hσ⟩ := transport_eval _ _ (ker_move_eq hM h) he
  exact ⟨σ, fun i => by simpa using hσ (X i)⟩

/-- Right multiplication is realized entrywise, even if the period matrix is singular. -/
theorem right_automorphism {B : Matrix ι ι L} {r : Matrix ι ι k}
    (hr : IsUnit r)
    (h : ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
        aeval (flat (B * r.map (algebraMap k L))) p = 0) :
    ∃ σ : L ≃ₐ[k] L, B.map σ = B * r.map (algebraMap k L) := by
  obtain ⟨M, hM, he⟩ := right_matrix B r hr
  rw [← he] at h
  obtain ⟨σ, hσ⟩ := move_automorphism hM (show Preserves (flat B) M from h)
  rw [he] at hσ
  exact ⟨σ, Matrix.ext fun i j => hσ (i,j)⟩

#print axioms right_automorphism

end PeriodFactor.FiniteMotion
