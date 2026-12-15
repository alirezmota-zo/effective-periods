import PeriodFactor.HarmonicFrame

/-! The smaller generating family can literally contain all three named periods.
The weight-eight substitution is made before considering any ambient action. -/
noncomputable section
namespace PeriodFactor.Numbers
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

theorem recover_zeta332 {S : Subalgebra k ℂ} (ht : (tau : ℂ) ∈ S)
    (hx : (zetaThree : ℂ) ∈ S) (hy : (zeta32 : ℂ) ∈ S) (hz : (zeta35 : ℂ) ∈ S) :
    (zeta332 : ℂ) ∈ S := by
  have he : zeta332 = algebraMap k P (200 : k)⁻¹ *
      (hoffmanLower tau zetaThree zeta32 - 540 * zeta35) := by
    rw [← hoffman_eight, add_sub_cancel_right, ← mul_assoc]
    have e : algebraMap k P (200 : k)⁻¹ * 200 = 1 := by
      simpa only [map_one,map_mul,map_ofNat] using
        congrArg (algebraMap k P) (inv_mul_cancel₀ (by norm_num : (200 : k) ≠ 0))
    rw [e,one_mul]
  rw [he]
  exact (S.comap P.val).mul_mem ((S.comap P.val).algebraMap_mem _)
    ((S.comap P.val).sub_mem (hoffmanLower_mem (S.comap P.val) ht hx hy)
      ((S.comap P.val).mul_mem ((S.comap P.val).natCast_mem 540) hz))

namespace GeneratingFrame
variable (G : GeneratingFrame)

def N : Set ℂ :=
  (G.L ∪ {(zetaThree : ℂ), (zeta32 : ℂ), (zeta322 : ℂ), (zeta35 : ℂ)}) ∪ ⋃ n, G.higher.B n

theorem N_sub : G.N ⊆ zetaLog := by
  rintro x ((hl | h) | hb)
  · exact G.R_sub (Or.inl (Or.inl hl))
  · rcases h with rfl | rfl | rfl | h
    · exact named_mem.1
    · exact G.R_sub (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact G.R_sub (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact named_mem.2.1
  · exact G.R_sub (Or.inr hb)

theorem small_named : zetaLog = Algebra.adjoin k (insert (tau : ℂ) G.N) := by
  let S := Algebra.adjoin k (insert (tau : ℂ) G.N)
  have ht : (tau : ℂ) ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hN : G.N ⊆ S := fun _ h => Algebra.subset_adjoin (Set.mem_insert_of_mem _ h)
  refine le_antisymm ?_ (Algebra.adjoin_le (Set.insert_subset
    (Algebra.subset_adjoin (s := zetaLogValues) (Or.inl rfl)) G.N_sub))
  rw [G.smaller]
  apply Algebra.adjoin_le
  refine Set.insert_subset ht ?_
  rintro x ((hl | h) | hb)
  · exact hN (Or.inl (Or.inl hl))
  · have hx : (zetaThree : ℂ) ∈ S := hN (Or.inl (Or.inr (Or.inl rfl)))
    have hy : (zeta32 : ℂ) ∈ S := hN (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    rcases h with rfl | rfl | rfl | h
    · exact hx
    · exact hy
    · exact hN (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact recover_zeta332 ht hx hy (hN (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · exact hN (Or.inr hb)

theorem large_named : iterated = Algebra.adjoin k (insert (tau : ℂ) (G.N ∪ G.T)) := by
  apply iterated_eq_adjoin_union G.N_sub G.T_sub G.small_named
  rintro S hS hT x ⟨d,hx⟩
  exact G.extra.generate S hS (fun n _ h => hT (Set.mem_iUnion.mpr ⟨n,h⟩)) d hx

theorem N_mem : G.N ⊆ P := fun _ h => zetaLog_le (G.N_sub h)
theorem NT_mem : G.N ∪ G.T ⊆ P :=
  Set.union_subset G.N_mem (fun _ h => iterated_le (G.T_sub h))

def namedY := family (G.N ∪ G.T) G.NT_mem
def incl : ↥G.N ↪ ↥(G.N ∪ G.T) := Set.embeddingOfSubset _ _ Set.subset_union_left

theorem named_small_range :
    (P.val.comp (present k tau (G.namedY ∘ G.incl))).range = zetaLog :=
  (range_present_family G.N G.N_mem).trans G.small_named.symm

theorem named_large_range : (P.val.comp (present k tau G.namedY)).range = iterated :=
  (range_present_family (G.N ∪ G.T) G.NT_mem).trans G.large_named.symm

theorem named : Named (G.namedY ∘ G.incl) := by
  change Named (family G.N G.N_mem)
  simp only [Named, family_mem]
  exact ⟨Or.inl (Or.inr (Or.inl rfl)),Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
    Or.inl (Or.inl G.two)⟩

end GeneratingFrame

theorem named_numerical_generators :
    ∃ (σ ρ : Type) (y : σ → P) (f : ρ ↪ σ),
      (P.val.comp (present k tau y)).range = iterated ∧
      (P.val.comp (present k tau (y ∘ f))).range = zetaLog ∧
      Named (y ∘ f) := by
  obtain ⟨G⟩ := GeneratingFrame.exists_frame
  exact ⟨_,_,G.namedY,G.incl,G.named_large_range,G.named_small_range,G.named⟩

theorem target_of_named_tests {I : Type} (D : HodgeData I) (G : GeneratingFrame)
    (H : FilteredMotion.CoordinateTests k G.namedY tau) : Target :=
  target_of_filtered D G.incl H G.named_large_range G.named_small_range G.named

end PeriodFactor.Numbers
