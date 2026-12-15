import RawSeparation

/-! # Uniqueness and existence of coordinates modulo all earlier weights -/
noncomputable section
namespace PeriodFactor.Numbers.Selection
open PeriodFactor.Moving

theorem coordinates {r : ℕ → Set ℂ} (D : Selection {(tau:ℂ)} r)
    (h : ∀ n, r n ⊆ P) (s : ℕ) {v : ℂ} (hv : v ∈ Submodule.span k (r s)) :
    ∃! c : Fiber (fun i : D.Ix => i.1) s →₀ k,
      v - (∑ j ∈ c.support, c j • ((D.picks h j.val : P) : ℂ)) ∈
        lowerWeights {(tau:ℂ)} r s := by
  let J := Fiber (fun i : D.Ix => i.1) s
  let A := (lowerWeights {(tau:ℂ)} r s).toSubmodule
  let q := A.mkQ
  let f (j : J) : ℂ := (D.picks h j.val : ℂ)
  let L := Finsupp.linearCombination k (q ∘ f)
  have contains : Submodule.span k (r s) ≤ (LinearMap.range L).comap q := by
    apply Submodule.span_le.mpr
    intro x hx
    change q x ∈ LinearMap.range L
    rw [Finsupp.range_linearCombination]
    apply Submodule.span_mono _ (D.spans s ⟨x,hx,rfl⟩)
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨⟨⟨s,y,hy⟩,rfl⟩,rfl⟩
  have eval (c : J →₀ k) : q (∑ j ∈ c.support, c j • f j) = L c := by
    rw [map_sum]
    simp_rw [map_smul]
    rfl
  have ii : Function.Injective L := by
    intro a b e
    apply sub_eq_zero.mp
    by_contra hn
    apply (D.separation h s (a-b) hn).2
    apply (Submodule.Quotient.mk_eq_zero A).mp
    change q (∑ j ∈ (a-b).support, (a-b) j • f j) = 0
    rw [eval,map_sub,e,sub_self]
  have criterion (c : J →₀ k) : v - (∑ j ∈ c.support, c j • f j) ∈ A ↔ L c = q v := by
    rw [← Submodule.Quotient.mk_eq_zero A]
    change q (v - (∑ j ∈ c.support, c j • f j)) = 0 ↔ _
    rw [map_sub,eval,sub_eq_zero,eq_comm]
  obtain ⟨c,hc⟩ := (show q v ∈ LinearMap.range L from contains hv)
  exact ⟨c,(criterion c).mpr hc,fun b hb => ii (((criterion b).mp hb).trans hc.symm)⟩

end PeriodFactor.Numbers.Selection
#check PeriodFactor.Numbers.Selection.coordinates
#print axioms PeriodFactor.Numbers.Selection.coordinates

