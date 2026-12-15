import PeriodFactor.Specialization
import PeriodFactor.FiniteMotion

/-!
# Specializing matrices over a coefficient algebra

A matrix over a nontrivial finite type coefficient algebra has a specialization
to the algebraically closed base field. Relations that vanish on its action at
all base points also hold at the field-valued tuple after specialization.
-/
namespace PeriodFactor.FiniteMotion
open MvPolynomial
noncomputable section

/-- Every nonzero finite type algebra over an algebraically closed field has
a rational point. Nilpotents in the algebra are allowed. -/
theorem finite_point (k W : Type*) [Field k] [IsAlgClosed k] [CommRing W] [Nontrivial W]
    [Algebra k W] [Algebra.FiniteType k W] : Nonempty (W →ₐ[k] k) := by
  obtain ⟨n,p,hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k W)
  have hproper : RingHom.ker p.toRingHom ≠ ⊤ := by
    intro he
    have h1 : 1 ∈ RingHom.ker p.toRingHom := by rw [he]; exact Submodule.mem_top
    have hz : p 1 = 0 := h1
    exact one_ne_zero ((map_one p).symm.trans hz)
  obtain ⟨I,hI,hker⟩ := Ideal.exists_le_maximal _ hproper
  obtain ⟨x,hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hI
  have hle : RingHom.ker p.toRingHom ≤ RingHom.ker (aeval (R := k) x).toRingHom := by
    intro q hq
    exact (mem_vanishingIdeal_singleton_iff _ _).mp (hx ▸ hker hq)
  exact ⟨p.liftOfSurjective hp (aeval x) hle⟩

variable {k K W ι : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [CommRing W] [Algebra k W] [Fintype ι]

/-- The row action over a commutative ring. The coefficient algebra need
not be a field. -/
def moveOver (v : ι → W) (M : Matrix ι ι W) (i : ι) : W :=
  ∑ j, v j * algebraMap W W (M j i)

omit [IsAlgClosed k] in
theorem moveOver_eq (v : ι → k) (M : Matrix ι ι k) : moveOver v M = move v M := rfl

omit [IsAlgClosed k] [Fintype ι] in
private theorem scale_eval (v : ι → W) (p : MvPolynomial ι k) :
    aeval v (MvPolynomial.map (algebraMap k W) p) = aeval v p := by
  rw [aeval_eq_eval₂Hom,aeval_eq_eval₂Hom,eval₂Hom_map_hom,
    ← IsScalarTower.algebraMap_eq k W W]

theorem preserve_specialize {b : ι → K} (M : Matrix ι ι W)
    (h : ∀ q : ι → k, Point b q → ∀ p : MvPolynomial ι k, aeval b p = 0 →
      aeval (moveOver (fun j => algebraMap k W (q j)) M)
        (MvPolynomial.map (algebraMap k W) p) = 0)
    (φ : W →ₐ[k] k) : Preserves b (M.map φ) := by
  intro p hp
  rw [← eval_move]
  apply dense 1 (by simp)
  intro q hq _
  rw [eval_move]
  have e := h q hq p hp
  rw [scale_eval] at e
  have r := congrArg φ e
  rw [comp_aeval_apply,map_zero] at r
  simpa only [moveOver,move,map_sum,map_mul,AlgHom.commutes,Algebra.algebraMap_self,
    RingHom.id_apply,Matrix.map_apply] using! r

end
end PeriodFactor.FiniteMotion
