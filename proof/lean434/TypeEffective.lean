import TypeMT
import ArchMixed

/-! # Effective dual CM systems
The trace-dual basis identifies both characters on the entire Hodge torus.
These conclusions use no comparison or generation conjecture. -/
noncomputable section
namespace PeriodFactor.Numbers.CMGeometry
open Matrix Galois NumberField
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.Exponential
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : IntermediateField ℚ k} [NumberField K] {p : CMType K} {Y : HSys ι}

theorem spectral_transpose_dual (b : Module.Basis ι ℚ K) (d : (K →+* ℂ) → ℂ) :
    (CMType.spectral b d)ᵀ = CMType.spectral b.traceDual d := by
  simp only [CMType.spectral_sum_rankOne,transpose_sum,transpose_smul,
    transpose_vecMulVec,Module.Basis.traceDual_traceDual]

def select (p : CMType K) (t : HT) (x : K →+* ℂ) : ℂ :=
  if x ∈ p then t.1.val else t.2.val

/-- Full two-parameter diagonalisation in dual homological coordinates. -/
theorem Models.split (h : Models Y p) :
    ∃ b : Module.Basis ι ℚ K, ∀ t : HT,
      (Y.T t).val = CMType.spectral b.traceDual (select p t) := by
  obtain ⟨b,J₀,hp,hr⟩ := h
  refine ⟨b,fun t => ?_⟩
  have he : CMType.spectral b ((select p t)⁻¹) = (Y.dual.T t).val := by
    apply (CMType.spectral_eq_iff b).mpr
    intro x
    rw [hr,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,hp x,smul_smul,← add_smul]
    congr 1
    by_cases hx : x ∈ p <;> simp [CMType.weight,select,hx] <;> field_simp <;> ring
  have hu : ((Y.T t)⁻¹).val = CMType.spectral b.traceDual ((select p t)⁻¹) := by
    rw [← spectral_transpose_dual,he,RSys.dual_T,glDual_val,transpose_transpose]
  apply ((Y.T t)⁻¹).isUnit.mul_left_inj.mp
  rw [Units.mul_inv,hu,← map_mul]
  have hs : select p t * (select p t)⁻¹ = 1 := by
    funext x
    simp only [Pi.mul_apply,Pi.inv_apply,Pi.one_apply]
    apply mul_inv_cancel₀
    unfold select
    split <;> exact Units.ne_zero _
  rw [hs,map_one]

theorem Models.pureWeight (h : Models Y p) : Y.PureWeight id 1 := by
  obtain ⟨b,hb⟩ := h.split
  apply RSys.pureWeight_iff_mulVec.mpr
  intro z x
  have e : select p (z,z) = (z:ℂ) • (1 : (K →+* ℂ) → ℂ) := by
    funext y
    simp [select]
  rw [id_eq,hb,e,map_smul,map_one,smul_mulVec,one_mulVec,_root_.zpow_one]

theorem Models.F_zero (h : Models Y p) : Y.F id 0 = ⊤ := by
  obtain ⟨b,hb⟩ := h.split
  apply top_unique
  intro v _
  rw [← sum_embeddings_smul b.traceDual v]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  let i : ℤ × ℤ := if x ∈ p then (1,0) else (0,1)
  have hi : 0 ≤ i.1 := by unfold i; split <;> simp
  apply (le_iSup₂_of_le i hi le_rfl : Y.hodgePiece id i ≤ Y.F id 0)
  apply RSys.mem_hodgePiece.mpr
  intro t
  rw [id_eq,hb,CMType.spectral_mulVec]
  by_cases hx : x ∈ p <;> simp [i,select,hx,hodgeChar_apply]

theorem Models.effective (h : Models Y p) (hm : Y.IsMHS id) :
    ∀ i, Y.hodgePiece id i ≠ ⊥ → 0 ≤ i.1 :=
  (Arch.effective_iff hm).mp h.F_zero

theorem Models.stage (h : Models Y p) {S : RSys.Pred qbar HT}
    (hc : S.TensorClosed)
    (comp : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] (Z : HSys a),
      S Z → Z.ArchComparison) (hy : S Y) : Arch.Stage Y :=
  Arch.Stage.of_filtration hc comp hy h.F_zero

end PeriodFactor.Numbers.CMGeometry
#print axioms PeriodFactor.Numbers.CMGeometry.Models.split
#print axioms PeriodFactor.Numbers.CMGeometry.Models.pureWeight
#print axioms PeriodFactor.Numbers.CMGeometry.Models.F_zero
#print axioms PeriodFactor.Numbers.CMGeometry.Models.stage

