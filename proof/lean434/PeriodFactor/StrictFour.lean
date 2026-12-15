import PeriodFactor.EightIndependence

/-!
# Changing generators from the strict word family in weights at most eight

Only the four labels for π², ζ(3), ζ(5) and the word (3,3,2) are used.
The Tate parameter is algebraic over π² and conversely. The last change
is the exact numerical weight-eight identity with nonzero leading scalar.
-/
noncomputable section
namespace PeriodFactor.Numbers
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 200000

private theorem strict_tau_sq :
    (tau : ℂ)^2 = algebraMap k ℂ (-4) * (Real.pi : ℂ)^2 := by
  rw [coe_tau,mul_pow _ Complex.I,Complex.I_sq,map_neg,map_ofNat]
  ring

private theorem strict_tau_alg {s : Set ℂ} (h : (Real.pi : ℂ)^2 ∈ s) :
    IsAlgebraic (Algebra.adjoin k s) (tau : ℂ) := by
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [strict_tau_sq]
  exact isAlgebraic_algebraMap (⟨_,(Algebra.adjoin k s).mul_mem
    ((Algebra.adjoin k s).algebraMap_mem (-4)) (Algebra.subset_adjoin h)⟩ : Algebra.adjoin k s)

private theorem strict_replace_tau {s : Set ℂ} {z : ℂ}
    (ha : IsAlgebraic (Algebra.adjoin k (insert (tau:ℂ) s)) z) :
    IsAlgebraic (Algebra.adjoin k (insert ((Real.pi:ℂ)^2) s)) z := by
  apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ ha
  rintro u ⟨(rfl | hu),hn⟩
  · exact strict_tau_alg (Set.mem_insert _ _)
  · exact (hn (Set.mem_insert_of_mem _ hu)).elim

private theorem strict_word_alg
    (ha : IsAlgebraic (Algebra.adjoin k {(tau:ℂ),(zetaThree:ℂ),(zetaFive:ℂ)}) (zeta35:ℂ)) :
    IsAlgebraic (Algebra.adjoin k {(Real.pi:ℂ)^2,(zetaThree:ℂ),(zetaFive:ℂ)}) (zeta332:ℂ) := by
  let A := Algebra.adjoin k {(Real.pi:ℂ)^2,(zetaThree:ℂ),(zetaFive:ℂ)}
  have hc (c : k) : IsAlgebraic A (algebraMap k ℂ c) :=
    isAlgebraic_algebraMap (algebraMap k A c)
  have hn (n : ℕ) : IsAlgebraic A (n : ℂ) := by
    simpa only [map_natCast] using hc (n:k)
  have ht : IsAlgebraic A (tau:ℂ) := strict_tau_alg (by simp)
  have hx : IsAlgebraic A (zetaThree:ℂ) :=
    isAlgebraic_algebraMap (⟨(zetaThree:ℂ),Algebra.subset_adjoin (by simp)⟩ : A)
  have hy : IsAlgebraic A (zetaFive:ℂ) :=
    isAlgebraic_algebraMap (⟨(zetaFive:ℂ),Algebra.subset_adjoin (by simp)⟩ : A)
  have hz : IsAlgebraic A (zeta35:ℂ) := strict_replace_tau ha
  have e := congrArg P.val weight_eight_odd
  change 200 * (zeta332:ℂ) + 540 * (zeta35:ℂ) =
    algebraMap k ℂ (793/1451520) * (tau:ℂ)^8 -
    algebraMap k ℂ (50/3) * (tau:ℂ)^2 * (zetaThree:ℂ)^2 -
      1800 * (zetaThree:ℂ) * (zetaFive:ℂ) at e
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (by norm_num : (200:ℂ) ≠ 0))
    (by simpa only [Nat.cast_ofNat] using hn 200)
  rw [eq_sub_of_add_eq e]
  have ha' := ((((hc (793/1451520)).mul (ht.pow 8)).sub
    (((hc (50/3)).mul (ht.pow 2)).mul (hx.pow 2))).sub
    (((hn 1800).mul hx).mul hy)).sub ((hn 540).mul hz)
  simpa only [Nat.cast_ofNat] using ha'

theorem four_of_strict (H : AlgebraicIndependent k Strict.full) :
    AlgebraicIndependent k ![(tau:ℂ),(zetaThree:ℂ),(zetaFive:ℂ),(zeta35:ℂ)] := by
  have ht : Transcendental k (tau : ℂ) := by
    intro ha
    apply H.transcendental none
    change IsAlgebraic k ((Real.pi:ℂ)^2)
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero
      (by norm_num : algebraMap k ℂ (-4) ≠ 0)) (isAlgebraic_algebraMap (-4:k))
    rw [← strict_tau_sq]
    exact ha.pow 2
  have h3 := H.transcendental_adjoin (s := {none}) (i := some (.inl 0)) (by simp)
  have h5 := H.transcendental_adjoin (s := {none,some (.inl 0)}) (i := some (.inl 1)) (by simp)
  have h8 := H.transcendental_adjoin (s := {none,some (.inl 0),some (.inl 1)})
    (i := some (.inr ⟨[false,false,true],Strict.index332⟩)) (by simp)
  rw [Set.image_singleton] at h3
  rw [Set.image_pair] at h5
  rw [Set.image_insert_eq,Set.image_pair] at h8
  change Transcendental (Algebra.adjoin k {(Real.pi:ℂ)^2}) (Strict.value (.inl 0)) at h3
  change Transcendental (Algebra.adjoin k {(Real.pi:ℂ)^2,Strict.value (.inl 0)})
    (Strict.value (.inl 1)) at h5
  change Transcendental (Algebra.adjoin k {(Real.pi:ℂ)^2,Strict.value (.inl 0),Strict.value (.inl 1)})
    (Strict.value (.inr ⟨[false,false,true],Strict.index332⟩)) at h8
  rw [Strict.value3] at h3
  rw [Strict.value3,Strict.value5] at h5
  rw [Strict.value3,Strict.value5,Strict.value332] at h8
  let f : Fin 4 → ℂ := ![(tau:ℂ),(zetaThree:ℂ),(zetaFive:ℂ),(zeta35:ℂ)]
  have h0 : AlgebraicIndepOn k f {0} :=
    (algebraicIndependent_singleton_iff (⟨0,by simp⟩ : ({0} : Set (Fin 4)))).mpr ht
  have h1 : AlgebraicIndepOn k f {1,0} := h0.insert (by
    rw [Set.image_singleton]
    intro ha
    change IsAlgebraic (Algebra.adjoin k {(tau:ℂ)}) (zetaThree:ℂ) at ha
    apply h3
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ ha
    intro u hu
    rcases hu.1 with rfl
    exact strict_tau_alg (Set.mem_singleton _))
  have h2 : AlgebraicIndepOn k f {2,1,0} := h1.insert (by
    rw [Set.image_pair,Set.pair_comm]
    intro ha
    change IsAlgebraic (Algebra.adjoin k {(tau:ℂ),(zetaThree:ℂ)}) (zetaFive:ℂ) at ha
    exact h5 (strict_replace_tau (s := {(zetaThree:ℂ)}) ha))
  have h4 : AlgebraicIndepOn k f {3,2,1,0} := h2.insert (by
    rw [Set.image_insert_eq,Set.image_pair,
      show ({f 2,f 1,f 0} : Set ℂ) = {f 0,f 1,f 2} by ext t; simp; tauto]
    exact fun ha => h8 (strict_word_alg ha))
  rw [show ({3,2,1,0} : Set (Fin 4)) = Set.univ by ext i; fin_cases i <;> simp,
    AlgebraicIndepOn.univ] at h4
  exact h4

end PeriodFactor.Numbers
