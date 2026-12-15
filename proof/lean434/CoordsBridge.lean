import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
import PeriodFactor.KOrbit

/-! # The two matrix charts generate the upstream general linear coordinates -/
noncomputable section
namespace NumericalBridge
open OAI.NumberTheory.Transcendence.Groups PeriodFactor.Numbers
set_option maxHeartbeats 700000

private theorem coords_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Subalgebra ℂ ((Matrix ι ι ℂ)ˣ → ℂ)) :
    coords ((Matrix ι ι ℂ)ˣ) ≤ A ↔
      (∀ i j : ι, (fun g : (Matrix ι ι ℂ)ˣ => g.val i j) ∈ A) ∧
        ∀ i j : ι, (fun g : (Matrix ι ι ℂ)ˣ => (g⁻¹).val i j) ∈ A := by
  let C := Algebra.adjoin ℂ {(id : ℂ → ℂ)}
  let R := ⨆ j : ι, C.map (functionPull (fun v : ι → ℂ => v j))
  let M := ⨆ i : ι, R.map (functionPull (fun v : Matrix ι ι ℂ => v i))
  let S := (M.map (functionPull (@Prod.fst (Matrix ι ι ℂ) (Matrix ι ι ℂ)))) ⊔
    M.map (functionPull (@Prod.snd (Matrix ι ι ℂ) (Matrix ι ι ℂ)))
  change S.map (functionPull (fun g : (Matrix ι ι ℂ)ˣ => (g.val,(g⁻¹).val))) ≤ A ↔ _
  simp only [S,M,R,C,Subalgebra.map_le,sup_le_iff,iSup_le_iff,Algebra.adjoin_le_iff,
    Set.singleton_subset_iff]
  rfl

theorem coords_eq {ι : Type} [Fintype ι] [DecidableEq ι] :
    coords ((Matrix ι ι ℂ)ˣ) = Algebra.adjoin ℂ (Set.range (fun l : Bool × ι × ι =>
      fun g : (Matrix ι ι ℂ)ˣ => glEntries g l)) := by
  apply le_antisymm
  · rw [coords_le]
    exact ⟨fun i j => Algebra.subset_adjoin ⟨(false,i,j),rfl⟩,
      fun i j => Algebra.subset_adjoin ⟨(true,i,j),rfl⟩⟩
  · have e := (coords_le (coords ((Matrix ι ι ℂ)ˣ))).mp le_rfl
    apply Algebra.adjoin_le
    rintro _ ⟨⟨b,i,j⟩,rfl⟩
    cases b
    · exact e.1 i j
    · exact e.2 i j

end NumericalBridge
