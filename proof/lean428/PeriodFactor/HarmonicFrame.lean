import PeriodFactor.HarmonicMembers
import PeriodFactor.HarmonicTarget
import PeriodFactor.HarmonicLyndon
import PeriodFactor.HarmonicChoice
import PeriodFactor.HarmonicImage
import PeriodFactor.HarmonicLogs

/-!
# Two numerical generating families and one translation test

Selection asserts linear independence of classes modulo the previous
algebra at each stage. It makes no assertion of algebraic independence.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Harmonic MeasureTheory
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def zeta322 : P :=
  ⟨(Z [2,2,3] : ℂ), zetaLog_le (Z_mem_zetaLog (good_adm (by decide)))⟩

def coreWords : Set ℂ := {(zetaThree : ℂ), (zeta32 : ℂ), (zeta322 : ℂ), (zeta332 : ℂ)}

def laterWords (n : ℕ) : Set ℂ :=
  {z | ∃ w, Adm w ∧ Lyndon w ∧ 8 < w.sum ∧ w.sum = n ∧ z = (Z w : ℂ)}

def segmentsAt (d : ℕ) : Set ℂ := {v | ∃ (a b : ℂ) (w : Fin d → ℂ),
    IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b ∧ a ≠ b ∧ (∀ i, IsAlgebraic ℚ (w i)) ∧
    (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, a + (t : ℂ) * (b - a) ≠ w i) ∧
    IntegrableOn (segmentKernel a b w) (simplex d 0 1) ∧ v = segmentValue a b w}

structure GeneratingFrame where
  L : Set ℂ
  two : (logTwo : ℂ) ∈ L
  logs : ∀ x ∈ L, IsAlgebraic ℚ (Complex.exp x)
  indep : LinearIndependent ℚ (fun x : ↥(insert (tau : ℂ) L) => (x : ℂ))
  omitTau : (tau : ℂ) ∉ L
  spanLogs : ∀ z : ℂ, IsAlgebraic ℚ (Complex.exp z) →
    z ∈ Submodule.span ℚ (insert (tau : ℂ) L)
  higher : Selection (insert (tau : ℂ) (L ∪ coreWords)) laterWords
  extra : Selection (zetaLog : Set ℂ) segmentsAt

namespace GeneratingFrame

theorem exists_frame : Nonempty GeneratingFrame := by
  obtain ⟨L,h2,hL,hi,ho,hs⟩ := exists_log_generators
  exact ⟨⟨L,h2,hL,hi,ho,hs,(Selection.exists _ _).some,(Selection.exists _ _).some⟩⟩

variable (G : GeneratingFrame)

def R : Set ℂ := (G.L ∪ coreWords) ∪ ⋃ n, G.higher.B n
def T : Set ℂ := ⋃ n, G.extra.B n

theorem R_sub : G.R ⊆ zetaLog := by
  rintro x ((hl | hw) | hb)
  · exact Algebra.subset_adjoin (s := zetaLogValues) (Or.inr (Or.inl (G.logs x hl)))
  · rcases hw with rfl | rfl | rfl | h
    · exact named_mem.1
    · exact Z_mem_zetaLog (w := [2,3]) (good_adm (by decide))
    · exact Z_mem_zetaLog (w := [2,2,3]) (good_adm (by decide))
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact Z_mem_zetaLog (w := [2,3,3]) (good_adm (by decide))
  · obtain ⟨n,h⟩ := Set.mem_iUnion.mp hb
    obtain ⟨w,hw,_,_,_,rfl⟩ := G.higher.sub n h
    exact Z_mem_zetaLog hw

theorem T_sub : G.T ⊆ iterated := by
  intro x hx
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp hx
  exact Algebra.subset_adjoin (s := zetaLogValues ∪ segmentValues)
    (Or.inr ⟨n,G.extra.sub n h⟩)

theorem core_generate {S : Subalgebra k ℂ} (ht : (tau : ℂ) ∈ S) (hc : coreWords ⊆ S)
    {w : List ℕ} (hw : Adm w) (hne : w ≠ []) (hle : w.sum ≤ 8) : (Z w : ℂ) ∈ S := by
  apply small_mem S _ _ _ _ _ hw hne hle
  · rw [Z_basel, div_eq_mul_inv]
    apply S.mul_mem (S.neg_mem (S.pow_mem ht 2))
    simpa only [map_inv₀,map_ofNat] using S.algebraMap_mem (24 : k)⁻¹
  · rw [Z_three]
    exact hc (Or.inl rfl)
  · exact hc (Or.inr (Or.inl rfl))
  · exact hc (Or.inr (Or.inr (Or.inl rfl)))
  · exact hc (Or.inr (Or.inr (Or.inr rfl)))

theorem smaller : zetaLog = Algebra.adjoin k (insert (tau : ℂ) G.R) := by
  let S := Algebra.adjoin k (insert (tau : ℂ) G.R)
  have ht : (tau : ℂ) ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hR : G.R ⊆ S := fun _ h => Algebra.subset_adjoin (Set.mem_insert_of_mem _ h)
  have hL : G.L ⊆ S := fun _ h => hR (Or.inl (Or.inl h))
  have hc : coreWords ⊆ S := fun _ h => hR (Or.inl (Or.inr h))
  have high := G.higher.generate S
    (Set.insert_subset ht (Set.union_subset hL hc))
    (fun n _ h => hR (Or.inr (Set.mem_iUnion.mpr ⟨n,h⟩)))
  refine le_antisymm ?_ (Algebra.adjoin_le (Set.insert_subset
    (Algebra.subset_adjoin (s := zetaLogValues) (Or.inl rfl)) G.R_sub))
  rw [zetaLog_eq_lyndon]
  apply Algebra.adjoin_le
  rintro z (hz | ⟨w,hw,hl,rfl⟩)
  · exact log_mem_of_span ht (fun _ h => hL h) (G.spanLogs z hz)
  rcases le_or_gt w.sum 8 with h | h
  · exact core_generate ht hc hw hl.1 h
  · exact high w.sum ⟨w,hw,hl,h,rfl,rfl⟩

theorem larger : iterated = Algebra.adjoin k (insert (tau : ℂ) (G.R ∪ G.T)) := by
  apply iterated_eq_adjoin_union G.R_sub G.T_sub G.smaller
  rintro S hS hT x ⟨d,hx⟩
  exact G.extra.generate S hS (fun n _ h => hT (Set.mem_iUnion.mpr ⟨n,h⟩)) d hx

theorem R_mem : G.R ⊆ P := fun _ h => zetaLog_le (G.R_sub h)
theorem RT_mem : G.R ∪ G.T ⊆ P :=
  Set.union_subset G.R_mem (fun _ h => iterated_le (G.T_sub h))

def y := family (G.R ∪ G.T) G.RT_mem
def sub : ↥G.R ↪ ↥(G.R ∪ G.T) := Set.embeddingOfSubset _ _ Set.subset_union_left

theorem small_range :
    (P.val.comp (present k tau (G.y ∘ G.sub))).range = zetaLog :=
  (range_present_family G.R G.R_mem).trans G.smaller.symm

theorem large_range : (P.val.comp (present k tau G.y)).range = iterated :=
  (range_present_family (G.R ∪ G.T) G.RT_mem).trans G.larger.symm

theorem names : HoffmanNames (G.y ∘ G.sub) := by
  change HoffmanNames (family G.R G.R_mem)
  simp only [HoffmanNames, family_mem]
  exact ⟨Or.inl (Or.inr (Or.inl rfl)),Or.inl (Or.inr (Or.inr (Or.inl rfl))),
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),Or.inl (Or.inl G.two)⟩

end GeneratingFrame

theorem numerical_generators :
    ∃ (σ ρ : Type) (y : σ → P) (f : ρ ↪ σ),
      (P.val.comp (present k tau y)).range = iterated ∧
      (P.val.comp (present k tau (y ∘ f))).range = zetaLog ∧
      HoffmanNames (y ∘ f) := by
  obtain ⟨G⟩ := GeneratingFrame.exists_frame
  exact ⟨_,_,G.y,G.sub,G.large_range,G.small_range,G.names⟩

theorem target_of_frame {I : Type} (D : HodgeData I) (G : GeneratingFrame)
    (M : PointShifts G.y) : Target := by
  obtain ⟨Q,h⟩ := M.coordinates G.large_range
  have he := G.small_range
  have hn := G.names
  rw [← h] at he hn
  exact target_of_hoffman D (Q.subfamily G.sub he) Q hn

theorem target_of_frame_section {J I : Type} [Nonempty J] {A : J → Subalgebra k ℂ}
    {F : FiniteHodge A I} (C : FiniteComparison F) (G : GeneratingFrame)
    (S : SectionOrbit G.y) (hs : S.EntryTest) : Target :=
  target_of_frame C.data G (S.shifts hs)

end PeriodFactor.Numbers
