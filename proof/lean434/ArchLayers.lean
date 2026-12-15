import ArchGraded
import ArchRestrict

/-! Polarized layers of an archimedean comparison system, using the actual
rational Betti subobjects of its weight filtration. -/
noncomputable section
namespace PeriodFactor.Numbers.Arch
open OAI.NumberTheory.Transcendence.Groups Matrix PeriodFactor.OrbitDegree
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {K : IntermediateField ℚ ℂ} {X : RSys K HT n} {Y : RSys K HT m}

def PolarQuotients (X : RSys K HT n) : Prop :=
  ∀ (a : FI) (Y : RSys K HT a) (w : ℤ), Y.Subquotient X → Y.PureWeight id w →
    Y.Polarizable weilParam ((archTate K).linePow (-w))

lemma bounds (hx : X.IsMHS id) :
    (∃ b : ℤ, X.W id b = ⊥) ∧ (∃ t : ℤ, X.W id t = ⊤) := by
  constructor
  · let f : Module.End ℂ (n → ℂ) := (X.T (two,two)).val.mulVecLin
    let E := fun j : ℤ => f.eigenspace ((2:ℂ)^j)
    have hi : iSupIndep E :=
      f.eigenspaces_iSupIndep.comp (zpow_right_strictMono₀ (one_lt_two : (1:ℂ) < 2)).injective
    have hfin : {j | E j ≠ ⊥}.Finite := by
      letI := hi.fintypeNeBotOfFiniteDimensional
      change Finite {j // E j ≠ ⊥}
      infer_instance
    obtain ⟨b,hb⟩ := hfin.bddBelow
    refine ⟨b-1, eq_bot_iff.mpr (iSup₂_le fun i hi => ?_)⟩
    have h : X.hodgePiece id i ≤ E (i.1+i.2) := by
      intro x hx
      unfold E
      rw [Module.End.mem_eigenspace_iff,_root_.zpow_add₀ (show (2:ℂ) ≠ 0 by norm_num)]
      exact RSys.mem_hodgePiece.mp hx (two,two)
    exact h.trans (show E (i.1+i.2) = ⊥ from by
      by_contra hn
      have : b ≤ i.1+i.2 := hb hn
      omega).le
  · obtain ⟨M,hM⟩ := hx
    obtain ⟨t,ht⟩ := (M.finite_piece.image (fun i => i.1+i.2)).bddAbove
    refine ⟨t,top_unique (M.iSup_piece.ge.trans (iSup_le fun i => ?_))⟩
    by_cases hi : M.piece i = ⊥
    · exact hi.trans_le bot_le
    apply le_iSup₂_of_le i (ht ⟨i,hi,rfl⟩)
    intro x hx
    apply RSys.mem_hodgePiece.mpr
    intro z
    rw [hM.act]
    exact mem_hodgeSpace.mp (M.action_spec i hx) z

lemma twist_comm {f} (hf : X.IsHom Y f) (σ : GalC) (t : HT) (x : n → ℂ) :
    (twist σ (Y.T t)).val *ᵥ (f *ᵥ x) = f *ᵥ ((twist σ (X.T t)).val *ᵥ x) := by
  have ht := congrArg (twist σ) (hf.comm t)
  rw [twist_matrix_mul,twist_matrix_mul,hf.rat σ (.rat _)] at ht
  rw [mulVec_mulVec,mulVec_mulVec]
  exact congrArg (fun A => A *ᵥ x) ht.symm

lemma twist_stable {S : Submodule ℂ (n → ℂ)} (h : X.IsSub S)
    (σ : GalC) (x : n → ℂ) (hx : x ∈ S) : (action X σ).val *ᵥ x ∈ S := by
  have ht := h.defined σ (.rat _) (h.stable param (h.defined σ.symm (.rat _) hx))
  rw [twist_matrix_mulVec,twist_twist_symm] at ht
  exact ht

lemma graded_pure {w : ℤ} (π : (n → ℂ) →ₗ[ℂ] (m → ℂ))
    (hs : ∀ y, ∃ x ∈ X.W id w, π x = y)
    (hk : ∀ x ∈ X.W id (w-1), π x = 0)
    (he : ∀ t x, x ∈ X.W id w → (Y.T t).val *ᵥ π x = π ((X.T t).val *ᵥ x)) :
    Y.PureWeight id w ∧ ⨆ i, Y.hodgePiece id i = ⊤ := by
  have hr : ⊤ ≤ ⨆ i : ℤ × ℤ, ⨆ _ : w = i.1+i.2, Y.hodgePiece id i := by
    intro y _
    obtain ⟨x,hx,rfl⟩ := hs y
    suffices X.W id w ≤ (⨆ i : ℤ × ℤ, ⨆ _ : w = i.1+i.2,
        Y.hodgePiece id i).comap π from this hx
    refine iSup₂_le fun i hi v hv => ?_
    rw [Submodule.mem_comap]
    rcases hi.eq_or_lt with hi|hi
    · have hin : Y.hodgePiece id i ≤ ⨆ j : ℤ × ℤ, ⨆ _ : w = j.1+j.2, Y.hodgePiece id j :=
        le_iSup₂_of_le i hi.symm le_rfl
      apply hin
      refine RSys.mem_hodgePiece.mpr fun t => ?_
      have hv' : v ∈ X.W id w := hi ▸ X.hodgePiece_le_W id i hv
      rw [id_eq,he t _ hv',show (X.T t).val *ᵥ v = _ from RSys.mem_hodgePiece.mp hv t,map_smul]
    · have hm := X.mono_W id (Int.le_sub_one_of_lt hi) (X.hodgePiece_le_W id i hv)
      rw [hk _ hm]
      exact Submodule.zero_mem _
  refine ⟨RSys.pureWeight_iff_mulVec.mpr ?_,
    top_unique (hr.trans (iSup₂_le fun i _ => le_iSup _ i))⟩
  intro z
  suffices ⊤ ≤ Module.End.eigenspace (Y.T (z,z)).val.mulVecLin ((z : ℂ)^w) from
    fun _ => Module.End.mem_eigenspace_iff.mp (this trivial)
  refine hr.trans (iSup₂_le fun i he' v hv => ?_)
  rw [Module.End.mem_eigenspace_iff, he', zpow_add₀ z.ne_zero]
  exact RSys.mem_hodgePiece.mp hv (z,z)

lemma layer_exists (hx : X.GoodWeights id) (hp : PolarQuotients X) (w : ℤ) :
    Nonempty (PureLayer cc (fun i => Matrix.toLin' (action X i).val)
      (X.W id (w-1)) (X.W id w)) := by
  obtain ⟨a,Z,f,hf,hi,hr⟩ := mono_sys (hx.isSub_W w)
  obtain ⟨b,Y,g,hg,hs,hk⟩ := epi_sys (comap_sub hf (hx.isSub_W (w-1)))
  obtain ⟨r,hr'⟩ := f.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let π := g.mulVecLin.comp r
  have pi (u) : π (f *ᵥ u) = g *ᵥ u := by
    change g *ᵥ r (f.mulVecLin u) = _
    rw [show r (f.mulVecLin u) = u from LinearMap.congr_fun hr' u]
  have onto (y) : ∃ x ∈ X.W id w, π x = y := by
    obtain ⟨u,rfl⟩ := hs y
    exact ⟨f *ᵥ u,hr.le ⟨u,rfl⟩,pi u⟩
  have ker (x) (h : x ∈ X.W id w) : π x = 0 ↔ x ∈ X.W id (w-1) := by
    obtain ⟨u,rfl⟩ := hr.ge h
    rw [mulVecLin_apply,pi]
    exact show u ∈ g.mulVecLin.ker ↔ u ∈ (X.W id (w-1)).comap f.mulVecLin by rw [hk]
  have equiv (i : GalC) (t : HT) (x) (h : x ∈ X.W id w) :
      (twist i (Y.T t)).val *ᵥ π x = π ((twist i (X.T t)).val *ᵥ x) := by
    obtain ⟨u,rfl⟩ := hr.ge h
    rw [mulVecLin_apply, pi, twist_comm hg, twist_comm hf, pi]
  obtain ⟨hw,he⟩ := graded_pure (X := X) (Y := Y) π onto
    (fun x h => (ker x (X.mono_W id (by omega : w-1 ≤ w) h)).mpr h)
    (fun t x h => by simpa only [twist_refl] using equiv (RingEquiv.refl ℂ) t x h)
  obtain ⟨B,hB⟩ := hp b Y w ⟨a,Z,f,g,hf,hi,hg,hs⟩ hw
  exact ⟨{ E := b → ℂ, P := purePolar hw he hB, π := π,
           kernel := fun x h => (ker x h).mp,
           equivariant := fun i => equiv i param }⟩

def layers (hx : X.GoodWeights id) (hp : PolarQuotients X) :
    PolarizedLayers cc (fun i => Matrix.toLin' (action X i).val) := by
  let b := (bounds hx.mhs).1.choose
  have hb : X.W id b = ⊥ := (bounds hx.mhs).1.choose_spec
  refine { W := fun j => X.W id (b+j)
           bot := by simpa using hb
           exhaust := ?_
           stable := fun j i x h => twist_stable (hx.isSub_W _) i x h
           layer := fun j => Classical.choice ?_ }
  · intro x
    obtain ⟨t,ht⟩ := (bounds hx.mhs).2
    exact ⟨(t-b).toNat, X.mono_W id (by omega : t ≤ b+((t-b).toNat:ℤ))
      (ht.ge (Submodule.mem_top (x := x)))⟩
  · simpa only [Nat.cast_succ,← add_assoc,add_sub_cancel_right] using
      layer_exists hx hp (b + ((j+1:ℕ):ℤ))

def block (X : RSys K HT n) {G : Subgroup (GL n ℂ)} (hx : X.GoodWeights id)
    (hp : PolarQuotients X) (hle : X.mt id ≤ G) : BlockPolar G where
  H := GalC
  restrict := restrict
  onto := restrict_surj
  c := cc
  conj := restrict_cc
  U := action X
  mem σ := hle (X.definedOver_mt id σ (.rat _) (X.T_mem_mt id param))
  layers := layers hx hp

end PeriodFactor.Numbers.Arch
