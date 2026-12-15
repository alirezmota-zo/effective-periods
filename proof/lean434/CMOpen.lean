import CMReduction

/-! # Clearing Tate denominators in the ring of periods -/

noncomputable section
namespace PeriodFactor.Numbers.CMPairs

def opened : Subalgebra k ℂ := Algebra.adjoin k (insert ((tau : ℂ)⁻¹) (P : Set ℂ))

private theorem tau_nonzero : (tau : ℂ) ≠ 0 := fun h => tau_ne_zero (Subtype.ext h)

theorem mem_iff (z : ℂ) : z ∈ opened ↔
    ∃ (d : ℕ) (a : P), (tau : ℂ)^d * z = (a : ℂ) := by
  constructor
  · intro h
    unfold opened at h
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ tau_nonzero]; rfl⟩
      · exact ⟨0, ⟨x, hx⟩, by rw [pow_zero, one_mul]⟩
    | algebraMap r =>
      exact ⟨0, algebraMap k P r, by rw [pow_zero, one_mul]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨d, a, ha⟩ := hx
      obtain ⟨e, b, hb⟩ := hy
      refine ⟨d+e, a * tau^e + tau^d * b, ?_⟩
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow,
        Subalgebra.coe_pow, ← ha, ← hb, pow_add]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨d, a, ha⟩ := hx
      obtain ⟨e, b, hb⟩ := hy
      exact ⟨d+e, a*b, by rw [Subalgebra.coe_mul, ← ha, ← hb, pow_add, mul_mul_mul_comm]⟩
  · rintro ⟨d, a, ha⟩
    have hi : (tau : ℂ)⁻¹ ∈ opened := Algebra.subset_adjoin (Set.mem_insert _ _)
    have hm : (a : ℂ) ∈ opened := Algebra.subset_adjoin (Set.mem_insert_of_mem _ a.property)
    have h := opened.mul_mem (opened.pow_mem hi d) hm
    rwa [← ha, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d tau_nonzero), one_mul] at h

theorem unit_iff (z : ℂ) (hz : z ≠ 0) : (z ∈ opened ∧ z⁻¹ ∈ opened) ↔
    ∃ (d : ℕ) (a : P), TateDiv a ∧ (tau : ℂ)^d * z = (a : ℂ) := by
  rw [mem_iff, mem_iff]
  constructor
  · rintro ⟨⟨d, a, ha⟩, ⟨e, b, hb⟩⟩
    refine ⟨d, a, ⟨d+e, b, ?_⟩, ha⟩
    apply Subtype.ext
    rw [Subalgebra.coe_pow, Subalgebra.coe_mul, ← ha, ← hb, pow_add,
      mul_mul_mul_comm _ z, mul_inv_cancel₀ hz, mul_one]
  · rintro ⟨d, a, ⟨m, b, hb⟩, ha⟩
    refine ⟨⟨d, a, ha⟩, m, tau^d*b, ?_⟩
    rw [← Subalgebra.coe_pow, hb, Subalgebra.coe_mul, ← ha, Subalgebra.coe_mul,
      Subalgebra.coe_pow, mul_right_comm _ (b : ℂ), mul_assoc _ z, mul_inv_cancel₀ hz, mul_one]

end PeriodFactor.Numbers.CMPairs
