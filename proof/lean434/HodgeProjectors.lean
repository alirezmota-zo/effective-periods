import DescentSolution

/-!
# Effective Hodge systems give Galois-stable projector filtrations

The Deligne decomposition supplies the first-index projectors by the
universal property of its internal direct sum. Projectors on the de Rham
side need not be defined over the algebraic numbers. Their image and
kernel bounds refer to the Hodge filtration, which is defined over them.
-/
noncomputable section
namespace NumericalBridge.Projectors
open PeriodFactor.Numbers Matrix DirectSum
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem on_pieces (M : MHS ι) {A B : Matrix ι ι ℂ}
    (h : ∀ i x, x ∈ M.piece i → A *ᵥ x = B *ᵥ x) : A = B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  refine M.internal.induction (motive := fun v => A *ᵥ v = B *ᵥ v) x h (by simp) ?_
  intro y z hy hz
  rw [mulVec_add,mulVec_add,hy,hz]

private def bettiProjector (M : MHS ι) (j : ℕ) : Matrix ι ι ℂ :=
  LinearMap.toMatrix' (M.internal.lift (fun i =>
    if i.1 = (j:ℤ) then (M.piece i).subtype else 0))

private theorem on_piece (M : MHS ι) (j : ℕ) {i : ℤ × ℤ} {v : ι → ℂ}
    (h : v ∈ M.piece i) :
    bettiProjector M j *ᵥ v = if i.1 = (j:ℤ) then v else 0 := by
  rw [bettiProjector, LinearMap.toMatrix'_mulVec,M.internal.lift_apply _ h]
  split <;> rfl

private def relevant (M : MHS ι) : Finset ℕ :=
  M.finite_piece.toFinset.image (fun i => i.1.toNat)

private theorem occurs (M : MHS ι) (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1)
    (i : ℤ × ℤ) (hne : M.piece i ≠ ⊥) :
    ∃ j ∈ relevant M, i.1 = (j:ℤ) :=
  ⟨i.1.toNat, Finset.mem_image.mpr ⟨i,(M.finite_piece.mem_toFinset).mpr hne,rfl⟩,
    (Int.toNat_of_nonneg (he i hne)).symm⟩

private def bettiSplit (M : MHS ι) (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1) :
    Split ι (relevant M) where
  P := bettiProjector M
  complete := by
    apply on_pieces M
    intro i x hx
    by_cases hne : M.piece i = ⊥
    · rw [hne,Submodule.mem_bot] at hx
      simp [hx]
    obtain ⟨j,hj,eq⟩ := occurs M he i hne
    rw [one_mulVec,sum_mulVec,Finset.sum_eq_single_of_mem j hj]
    · rw [on_piece M j hx,if_pos eq]
    intro l _ hlj
    rw [on_piece M l hx,if_neg (by omega)]
  ortho j _ l _ := by
    apply on_pieces M
    intro i x hx
    rw [← mulVec_mulVec,on_piece M l hx]
    by_cases hl : i.1 = (l:ℤ)
    · rw [if_pos hl,on_piece M j hx]
      by_cases hj : j = l
      · subst j
        rw [if_pos rfl,on_piece M l hx]
      rw [if_neg hj,zero_mulVec,if_neg (by omega)]
    rw [if_neg hl,mulVec_zero]
    by_cases hj : j = l
    · subst j
      rw [if_pos rfl,on_piece M l hx,if_neg hl]
    rw [if_neg hj,zero_mulVec]

private theorem betti_action (M : MHS ι) (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1) (t : ℂˣ) :
    (M.mu t).val = (bettiSplit M he).mu t := by
  apply on_pieces M
  intro i x hx
  by_cases hne : M.piece i = ⊥
  · rw [hne,Submodule.mem_bot] at hx
    simp [hx]
  obtain ⟨j,hj,eq⟩ := occurs M he i hne
  rw [HodgeSpan.weight M t i x hx,eq,zpow_natCast,Split.mu,sum_mulVec,
    Finset.sum_eq_single_of_mem j hj]
  · rw [smul_mulVec]
    change _ = _ • (bettiProjector M j *ᵥ x)
    rw [on_piece M j hx,if_pos eq]
  intro l _ hlj
  rw [smul_mulVec]
  change _ • (bettiProjector M l *ᵥ x) = _
  rw [on_piece M l hx,if_neg (by omega),smul_zero]

private theorem projector_image (M : MHS ι) (j : ℕ) (x : ι → ℂ) :
    bettiProjector M j *ᵥ x ∈ M.F j := by
  refine M.internal.induction (motive := fun v => bettiProjector M j *ᵥ v ∈ M.F j)
    x ?_ (by simp) ?_
  · intro i y hy
    rw [on_piece M j hy]
    split
    · rename_i he
      rw [← he]
      exact delignePiece_le_F _ _ _ i hy
    exact Submodule.zero_mem _
  intro y z hy hz
  rw [mulVec_add]
  exact Submodule.add_mem _ hy hz

private theorem projector_kernel (M : MHS ι) {i j : ℕ} (hij : i < j) {x : ι → ℂ}
    (hx : x ∈ M.F j) : bettiProjector M i *ᵥ x = 0 := by
  rw [M.opposed.F_eq_part] at hx
  refine DirectSum.part_induction (motive := fun v => bettiProjector M i *ᵥ v = 0)
    hx ?_ (by simp) ?_
  · intro a ha v hv
    rw [on_piece M i (i := a) hv,if_neg (by omega)]
  intro y z hy hz
  rw [mulVec_add,hy,hz,add_zero]

private def deRhamSplit (X : RSys qbar HT ι) (M : MHS ι)
    (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1) : Split ι (relevant M) :=
  (bettiSplit M he).conjugated X.P.val (X.P⁻¹).val X.P.val_inv X.P.inv_val

private theorem deRham_image (X : RSys qbar HT ι) (M : MHS ι)
    (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1) (j : ℕ) (x : ι → ℂ) :
    (deRhamSplit X M he).P j *ᵥ x ∈ X.dRSub (M.F j) := by
  change (X.P.val * bettiProjector M j * (X.P⁻¹).val) *ᵥ x ∈ _
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact ⟨_,projector_image M j _,rfl⟩

private theorem deRham_kernel (X : RSys qbar HT ι) (M : MHS ι)
    (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1) {i j : ℕ} (hij : i < j)
    {x : ι → ℂ} (hx : x ∈ X.dRSub (M.F j)) :
    (deRhamSplit X M he).P i *ᵥ x = 0 := by
  obtain ⟨u,hu,rfl⟩ := hx
  change (X.P.val * bettiProjector M i * (X.P⁻¹).val) *ᵥ (X.P.val *ᵥ u) = 0
  rw [mulVec_mulVec,Matrix.mul_assoc _ (X.P⁻¹).val,Units.inv_mul,Matrix.mul_one,
    ← mulVec_mulVec,projector_kernel M hij hu,mulVec_zero]

/-- The Galois-stable Hodge filtration in de Rham coordinates forces
the upper triangular relation between every conjugate pair of splittings. -/
theorem hodge_split (X : RSys qbar HT ι) (H : Arch.Stage X) :
    ∃ s : Finset ℕ, ∃ D : Split ι s,
      (∀ σ : ℂ ≃ₐ[k] ℂ, D.Preserves (D.map σ)) ∧
      ∀ t : ℂˣ, (X.T (t,1)).val * (X.P⁻¹).val = (X.P⁻¹).val * D.mu (t:ℂ) := by
  obtain ⟨M,hm⟩ := H.mhs
  let he := H.piece hm
  let D := deRhamSplit X M he
  refine ⟨relevant M,D,?_,?_⟩
  · intro σ i _ j _ hij
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← mulVec_mulVec,zero_mulVec]
    let τ := σ.toRingEquiv
    let y := D.P j *ᵥ x
    have hfix : Fixes τ.symm qbar := fun r => σ.symm.commutes r
    have hy : twist τ.symm y ∈ X.dRSub (M.F j) :=
      hm.defined j τ.symm hfix (deRham_image X M he j x)
    have hx : D.P i *ᵥ twist τ.symm y = 0 := deRham_kernel X M he hij hy
    have ht := congrArg (twist τ) hx
    rw [twist_matrix_mulVec,twist_twist_symm] at ht
    have hz : twist τ (0 : ι → ℂ) = 0 := funext fun _ => map_zero τ
    rw [hz] at ht
    exact ht
  intro t
  change (X.T (id (t,1))).val * _ = _
  rw [hm.act,← M.mu_apply,betti_action M he]
  unfold D deRhamSplit
  rw [Split.conjugated_mu,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]

#print axioms hodge_split
end NumericalBridge.Projectors
