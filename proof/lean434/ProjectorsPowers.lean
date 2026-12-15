import ProjectorsFinite
import PeriodFactor.ExpOrbit

/-! # Entrywise polynomial interpolation of powers of a unipotent matrix -/
noncomputable section
namespace NumericalBridge.Projectors
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Matrix ι ι ℂ}

theorem nilpotent_inv (hu : IsUnit Y) (h : IsNilpotent (Y - 1)) :
    IsNilpotent (Y⁻¹ - 1) := by
  have hd := Y.isUnit_iff_isUnit_det.mp hu
  have e : -Y⁻¹ * (Y - 1) = Y⁻¹ - 1 := by
    rw [neg_mul, mul_sub, mul_one, Y.nonsing_inv_mul hd, neg_sub]
  have hc : Commute (-Y⁻¹) (Y - 1) := by
    change -Y⁻¹ * (Y - 1) = (Y - 1) * -Y⁻¹
    rw [e, mul_neg, sub_mul, one_mul, Y.mul_nonsing_inv hd, neg_sub]
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_⟩
  rw [← e, hc.mul_pow, hr, mul_zero]

theorem poly_entry (h : IsNilpotent (Y - 1)) (i j : ι) :
    ∃ p : Polynomial ℂ, ∀ m : ℕ, (Y^m) i j = p.eval (m:ℂ) := by
  let f := Algebra.lmul ℂ (Matrix ι ι ℂ)
  have he : (1 : Matrix ι ι ℂ) ∈ (f Y).maxGenEigenspace 1 := by
    obtain ⟨n,hn⟩ := h
    refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨n,?_⟩
    rw [one_smul, ← map_one f, ← map_sub, ← map_pow, hn, map_zero]
    rfl
  obtain ⟨p,hp⟩ := PeriodFactor.ExpOrbit.generalized (f Y) 1 1 he
    (Matrix.entryLinearMap ℂ ℂ i j)
  refine ⟨p, fun m => ?_⟩
  have hpm := hp m
  rw [← map_pow, Units.val_one, one_pow, one_mul] at hpm
  change (Y^m * 1 : Matrix ι ι ℂ) i j = _ at hpm
  rwa [mul_one] at hpm

theorem poly_powers (h : IsNilpotent (Y - 1)) :
    ∃ U : ℂ → Matrix ι ι ℂ, (∀ i j, ∃ p : Polynomial ℂ, ∀ z : ℂ, U z i j = p.eval z) ∧
      ∀ m : ℕ, U (m:ℂ) = Y^m := by
  choose p hp using poly_entry h
  exact ⟨fun z i j => (p i j).eval z, fun i j => ⟨p i j, fun z => rfl⟩,
    fun m => Matrix.ext fun i j => (hp i j m).symm⟩

#print axioms poly_powers
#print axioms nilpotent_inv
end NumericalBridge.Projectors
