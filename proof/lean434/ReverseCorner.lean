import FamilyTest

/-! # Reversing the two odd weights in the comparison matrix

The bottom left entry stays fixed and the two off-diagonal odd values trade
places. Algebraic exchange permits the two automorphisms in the opposite
order. The proof never uses a scaling operator or a non-effective division.
-/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman (FreeGenerators PiOddIndependent)
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

def reverseEight : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(tau:ℂ)^8,0,0; (tau:ℂ)^3 * (zetaFive:ℂ),(tau:ℂ)^3,0;
      (cornerEight:ℂ),(zetaThree:ℂ),1]

theorem reverse_lower (h3 : LowerThree) (h5 : LowerFive) :
    Transcendental (Algebra.adjoin k {(tau:ℂ)}) (zetaFive:ℂ) ∧
    Transcendental (Algebra.adjoin k {(tau:ℂ),(zetaFive:ℂ)}) (zetaThree:ℂ) := by
  refine ⟨h5.of_tower_top_of_subalgebra_le (Algebra.adjoin_mono (by simp)),?_⟩
  by_cases ht : Transcendental k (tau:ℂ)
  · let f : Fin 3 → ℂ := ![(tau:ℂ),(zetaThree:ℂ),(zetaFive:ℂ)]
    have h0 : AlgebraicIndepOn k f {0} :=
      (algebraicIndependent_singleton_iff (⟨0,by simp⟩ : ({0} : Set (Fin 3)))).mpr ht
    have h1 : AlgebraicIndepOn k f {1,0} := h0.insert (by rw [Set.image_singleton]; exact h3)
    have h2 : AlgebraicIndepOn k f {2,1,0} := h1.insert (by
      rw [Set.image_pair,Set.pair_comm]
      exact h5)
    rw [show ({2,1,0} : Set (Fin 3)) = Set.univ by ext i; fin_cases i <;> simp,
      AlgebraicIndepOn.univ] at h2
    have ha := h2.transcendental_adjoin (s := {0,2}) (i := 1) (by decide)
    rw [Set.image_pair] at ha
    exact ha
  · have hal : IsAlgebraic k (tau:ℂ) := not_not.mp ht
    let f : Fin 2 → ℂ := ![(zetaThree:ℂ),(zetaFive:ℂ)]
    have h0 : AlgebraicIndepOn k f {0} :=
      (algebraicIndependent_singleton_iff (⟨0,by simp⟩ : ({0} : Set (Fin 2)))).mpr
        (h3.restrictScalars (algebraMap k (Algebra.adjoin k {(tau:ℂ)})).injective)
    have h1 : AlgebraicIndepOn k f {1,0} := h0.insert (by
      rw [Set.image_singleton]
      exact h5.of_tower_top_of_subalgebra_le (Algebra.adjoin_mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    rw [show ({1,0} : Set (Fin 2)) = Set.univ by ext i; fin_cases i <;> simp,
      AlgebraicIndepOn.univ] at h1
    have ha := h1.transcendental_adjoin (s := {1}) (i := 0) (by decide)
    rw [Set.image_singleton] at ha
    intro hz
    apply ha
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ hz
    rintro u ⟨(rfl | hu),hn⟩
    · exact hal.extendScalars (algebraMap k (Algebra.adjoin k {f 1})).injective
    · exact (hn hu).elim

private theorem reverse_mem (i j : Fin 3) : reverseEight i j ∈ P := by
  fin_cases i <;> fin_cases j
  · exact P.pow_mem tau.property 8
  · exact P.zero_mem
  · exact P.zero_mem
  · exact P.mul_mem (P.pow_mem tau.property 3) zetaFive.property
  · exact P.pow_mem tau.property 3
  · exact P.zero_mem
  · exact cornerEight.property
  · exact zetaThree.property
  · exact P.one_mem

variable {I : Type*} {p : RSys.Pred qbar I}

theorem FrameFamily.prime_reverse_lower (F : FrameFamily p) (C : Member p reverseEight)
    (h3 : LowerThree) (h5 : LowerFive) : Prime zeta35 := by
  have hu : IsUnit (algebraMap k P (-(5:k)⁻¹)) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : -(5:k)⁻¹ ≠ 0)).map (algebraMap k P)
  suffices hw : Windows k cornerEight from (associated_unit_mul_left zeta35 _ hu).prime hw.prime
  obtain ⟨t5,t3⟩ := reverse_lower h3 h5
  obtain ⟨σ,hs,hx⟩ := fixing_move t5
  have ht := hs _ (Algebra.subset_adjoin (Set.mem_singleton _))
  obtain ⟨η,he,hy⟩ := fixing_move t3
  have et := he _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have ex := he _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨Y,hY,e⟩ := C
  intro a b c
  obtain ⟨ι,_,_,X,hX,eff,cap⟩ := F.capture a b c
  let W := fromBlocks (X.P⁻¹).val 0 0 reverseEight
  have O : MatrixOrbit k W (X.sum Y).group := by
    unfold W
    rw [← e]
    exact system_orbit (X.sum Y) (F.comparison _ (F.closed.sum hX hY))
  have hW : ∀ l, flat W l ∈ P := by
    rintro ⟨i|i,j|j⟩
    · exact eff (i,j)
    · exact P.zero_mem
    · exact P.zero_mem
    · exact reverse_mem i j
  have rows : ThreeRows W (.inr 0) (.inr 1) (.inr 2) := by
    refine ⟨?_,?_,?_⟩ <;> rintro (l|l)
    all_goals first | (simp [W]; done) | (fin_cases l <;> rfl)
  have h : Shift k (flat W) (cornerEight:ℂ) := by
    apply O.ternary.corner O.unit rows (by simp) (by simp) (by simp) σ η
    · exact (map_pow σ (tau:ℂ) 8).trans (congrArg (· ^ 8) ht)
    · exact (map_pow σ (tau:ℂ) 3).trans (congrArg (· ^ 3) ht)
    · change σ ((tau:ℂ)^3 * (zetaFive:ℂ)) ≠ (tau:ℂ)^3 * (zetaFive:ℂ)
      rw [map_mul,map_pow,ht]
      exact fun e' => hx (mul_left_cancel₀ (pow_ne_zero 3 tau_cne) e')
    · exact (map_pow η (tau:ℂ) 8).trans (congrArg (· ^ 8) et)
    · exact (map_pow η (tau:ℂ) 3).trans (congrArg (· ^ 3) et)
    · change η ((tau:ℂ)^3 * (zetaFive:ℂ)) = (tau:ℂ)^3 * (zetaFive:ℂ)
      rw [map_mul,map_pow,et,ex]
    · exact hy
  have inc : Algebra.adjoin k (Set.range (flat (X.P⁻¹).val)) ≤
      Algebra.adjoin k (Set.range (flat W)) := by
    apply Algebra.adjoin_mono
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨(Sum.inl i,Sum.inl j),rfl⟩
  exact ⟨(ι ⊕ Fin 3) × (ι ⊕ Fin 3),inferInstance,inferInstance,
    liftTuple P (flat W) hW, lift_mem hW (inc (cap a (by simp))),
    lift_mem hW (inc (cap b (by simp))),lift_mem hW (inc (cap c (by simp))),
    lift_shift hW h⟩

theorem FrameFamily.prime_reverse (F : FrameFamily p) (C : Member p reverseEight)
    (H : PiOddIndependent) : Prime zeta35 := by
  have he : AlgebraicIndependent k (fun i : Option ℕ =>
      i.elim (Real.pi : ℂ) (fun n => riemannZeta (2*n+3))) := by
    have orig : AlgebraicIndependent k (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2*n+3)) := H
    convert orig using 1
    funext i
    cases i <;> rfl
  exact F.prime_reverse_lower C (odd_lower he).1 (odd_lower he).2

theorem FrameFamily.prime_reverse_free (F : FrameFamily p) (C : Member p reverseEight)
    (H : FreeGenerators) : Prime zeta35 := by
  obtain ⟨B⟩ := block_from_source H
  exact F.prime_reverse_lower C B.lower.1 B.lower.2

end NumericalBridge

#check NumericalBridge.FrameFamily.prime_reverse
#print axioms NumericalBridge.FrameFamily.prime_reverse
#print axioms NumericalBridge.FrameFamily.prime_reverse_free
