import NamedFrames

/-! # Transferring geometricity via a rational change of Betti basis
The Betti space is the rational column span in de Rham coordinates, as
in OpenAI's MixedTate/TMatrix/Tensor.lean. Only inclusion is needed.
-/
noncomputable section
namespace NumericalBridge
open Matrix
open OAI.NumberTheory.Transcendence
open Groups MixedTate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000
variable {p : RSys.Pred qbar HT} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev bettiSpace (M : TMatrix ι) : Submodule ℚ (ι → ℂ) :=
  Submodule.span ℚ (Set.range M.P.val.col)

private theorem mem_betti (N : TMatrix ι) (x : ι → ℂ) (hx : x ∈ bettiSpace N) :
    ∃ c : ι → ℚ, N.P.val *ᵥ (fun i => (c i : ℂ)) = x := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp hx
  refine ⟨c,?_⟩
  ext
  simp [Finset.sum_apply, mulVec, dotProduct, Rat.smul_def, mul_comm]

theorem betti_transfer_le (cl : p.TensorClosed) (M N : TMatrix ι) (hg : p M.toSys)
    (h : bettiSpace M ≤ bettiSpace N) (hd : M.deg = N.deg) : p N.toSys := by
  let Q : GL ι ℂ := N.P⁻¹ * M.P
  have dr : M.dR N Q.val = 1 := by
    rw [TMatrix.dR_eq_iff,Matrix.one_mul]
    change N.P.val * ((N.P⁻¹).val * M.P.val) = M.P.val
    rw [← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
  have hom : M.toSys.IsHom N.toSys Q.val := by
    refine ⟨?_,?_,fun t => ?_⟩
    · apply isRationalPoint_matrix_iff.mpr
      intro i j σ _
      obtain ⟨c,hc⟩ := mem_betti N (M.P.val.col j) (h (Submodule.subset_span ⟨j,rfl⟩))
      have e : Q.val i j = (c i : ℂ) := by
        change ((N.P⁻¹).val *ᵥ (M.P.val.col j)) i = _
        rw [← hc,mulVec_mulVec,Units.inv_mul,one_mulVec]
      change σ (Q.val i j) = _
      rw [e,map_ratCast]
    · change IsRationalPoint qbar (M.dR N Q.val)
      rw [dr]
      exact isRationalPoint_one
    · apply M.dR_injective N
      rw [TMatrix.dR_mul_T,TMatrix.dR_T_mul,dr,hd,Matrix.one_mul,Matrix.mul_one]
  refine cl.subquotient hg ⟨.of ι,M.toSys,1,Q.val,?_,?_,hom,(glLinear Q).surjective⟩
  · refine ⟨isRationalPoint_one,?_,fun _ => by simp⟩
    rw [RSys.dR,Matrix.mul_one,Units.mul_inv]
    exact isRationalPoint_one
  · intro x y e
    simpa using e

theorem betti_transfer (cl : p.TensorClosed) (M N : TMatrix ι) (hg : p M.toSys)
    (h : bettiSpace M = bettiSpace N) (hd : M.deg = N.deg) : p N.toSys :=
  betti_transfer_le cl M N hg h.le hd

namespace Depth.Ordinary
open Curves KZBridge MixedTate.Hoffman

theorem adapted_of_betti (cl : p.TensorClosed) {A : Words ℂ Bool} (h : IsKZ A)
    (n : ℕ) (M : TMatrix (Curves.Word Bool n)) (hg : p M.toSys)
    (hb : bettiSpace M = bettiSpace (matrix (seed_of_kz h) n))
    (hd : M.deg = (matrix (seed_of_kz h) n).deg) : p (adapted n).toSys := by
  rw [← adapted_eq h n]
  exact betti_transfer cl M _ hg hb hd

theorem adapted_of_betti_exists (cl : p.TensorClosed) {A : Words ℂ Bool} (h : IsKZ A)
    (n : ℕ) (hm : ∃ M : TMatrix (Curves.Word Bool n), p M.toSys ∧
      bettiSpace M = bettiSpace (matrix (seed_of_kz h) n) ∧
      M.deg = (matrix (seed_of_kz h) n).deg) : p (adapted n).toSys := by
  obtain ⟨M,hg,hb,hd⟩ := hm
  exact adapted_of_betti cl h n M hg hb hd

theorem adapted_of_columns (cl : p.TensorClosed) {A : Words ℂ Bool} (h : IsKZ A)
    (n : ℕ) (M : TMatrix (Curves.Word Bool n)) (hg : p M.toSys)
    (hb : ∀ i, M.P.val.col i ∈ bettiSpace (matrix (seed_of_kz h) n))
    (hd : ∀ i, M.deg i = i.val.length) : p (adapted n).toSys := by
  rw [← adapted_eq h n]
  refine betti_transfer_le cl M _ hg (Submodule.span_le.mpr ?_) (funext hd)
  rintro _ ⟨i,rfl⟩
  exact hb i

end Depth.Ordinary
end NumericalBridge

#print axioms NumericalBridge.betti_transfer
#print axioms NumericalBridge.Depth.Ordinary.adapted_of_betti
