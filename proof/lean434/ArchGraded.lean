import ArchCoordinates

/-! Construct subobjects, quotient objects, and their projections using
the rational coordinate charts of ArchCoordinates. -/
noncomputable section
namespace PeriodFactor.Numbers.Arch
open OAI.NumberTheory.Transcendence.Groups Matrix Module
set_option maxHeartbeats 1200000
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {K : IntermediateField ℚ ℂ} {X : RSys K HT n} {S : Submodule ℂ (n → ℂ)}

lemma mono_gl {f g : Matrix n m ℂ} (hf : Function.Injective f.mulVec)
    (hg : Function.Injective g.mulVec) (A : GL n ℂ)
    (h : ∀ x, A.val *ᵥ (f *ᵥ x) ∈ g.mulVecLin.range) :
    ∃ L : GL m ℂ, g * L.val = A.val * f := by
  obtain ⟨r,hr⟩ := g.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  let l := r.comp (A.val.mulVecLin.comp f.mulVecLin)
  have hl (x) : g *ᵥ l x = A.val *ᵥ (f *ᵥ x) := by
    obtain ⟨y,hy⟩ := h x
    change g *ᵥ r (A.val *ᵥ (f *ᵥ x)) = _
    rw [← hy,show r (g.mulVecLin y) = y from LinearMap.congr_fun hr y]
    rfl
  have hi : Function.Injective l := by
    intro x y eq
    exact hf ((glLinear A).injective ((hl x).symm.trans ((congrArg g.mulVec eq).trans (hl y))))
  let e := LinearEquiv.ofBijective l ⟨hi,LinearMap.surjective_of_injective hi⟩
  refine ⟨glLinear.symm e, ext_iff_mulVec.mpr fun x => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, glLinear_symm_mulVec]
  exact hl x

lemma epi_gl {f g : Matrix m n ℂ} (hf : Function.Surjective f.mulVec)
    (hg : Function.Surjective g.mulVec) (A : GL n ℂ)
    (h : ∀ x, f *ᵥ x = 0 → g *ᵥ (A.val *ᵥ x) = 0) :
    ∃ L : GL m ℂ, L.val * f = g * A.val := by
  obtain ⟨r,hr⟩ := f.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let l := g.mulVecLin.comp (A.val.mulVecLin.comp r)
  have hl (x) : l (f *ᵥ x) = g *ᵥ (A.val *ᵥ x) := by
    have hx : f *ᵥ r (f *ᵥ x) = f *ᵥ x := LinearMap.congr_fun hr (f *ᵥ x)
    have ht := h (r (f *ᵥ x) - x) (by rw [mulVec_sub, hx, sub_self])
    rw [mulVec_sub,mulVec_sub,sub_eq_zero] at ht
    exact ht
  have hs : Function.Surjective l := by
    intro y
    obtain ⟨x,hx⟩ := hg y
    obtain ⟨z,hz⟩ := (glLinear A).surjective x
    rw [glLinear_apply] at hz
    exact ⟨f *ᵥ z, by rw [hl,hz,hx]⟩
  let e := LinearEquiv.ofBijective l
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs,hs⟩
  refine ⟨glLinear.symm e, ext_iff_mulVec.mpr fun x => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, glLinear_symm_mulVec]
  exact hl x

lemma mono_sys (hs : X.IsSub S) :
    ∃ (a : FI) (Z : RSys K HT a) (f : Matrix n a ℂ),
      Z.IsHom X f ∧ Function.Injective f.mulVec ∧ f.mulVecLin.range = S := by
  obtain ⟨f,rf,hi,hf⟩ := mono_frame hs.defined rfl
  have hd : finrank ℂ (X.dRSub S) = finrank ℂ S := (glLinear X.P).finrank_map_eq S
  obtain ⟨g,rg,hj,hg⟩ := mono_frame hs.defined_dR hd
  have hf' (x) : f *ᵥ x ∈ S := hf.le (show f *ᵥ x ∈ f.mulVecLin.range from ⟨x,rfl⟩)
  obtain ⟨P,hp⟩ := mono_gl hi hj X.P (fun x => hg.symm ▸
    (show X.P.val *ᵥ (f *ᵥ x) ∈ X.dRSub S from ⟨_,hf' x,rfl⟩))
  choose T ht using fun i => mono_gl hi hi (X.T i)
    (fun x => hf.symm ▸ hs.stable i (hf' x))
  refine ⟨.of _,⟨P,T⟩,f,⟨rf,?_,ht⟩,hi,hf⟩
  change IsRationalPoint K (X.P.val * f * (P⁻¹).val)
  rw [← hp,Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  exact rg

lemma epi_sys (hs : X.IsSub S) :
    ∃ (a : FI) (Z : RSys K HT a) (f : Matrix a n ℂ),
      X.IsHom Z f ∧ Function.Surjective f.mulVec ∧ f.mulVecLin.ker = S := by
  obtain ⟨f,rf,hi,hf⟩ := epi_frame hs.defined rfl
  have hd : finrank ℂ (X.dRSub S) = finrank ℂ S := (glLinear X.P).finrank_map_eq S
  obtain ⟨g,rg,hj,hg⟩ := epi_frame hs.defined_dR (congrArg (Fintype.card n - ·) hd)
  have hf' (x) (hx : f *ᵥ x = 0) : x ∈ S := hf ▸ (show x ∈ f.mulVecLin.ker from hx)
  obtain ⟨P,hp⟩ := epi_gl hi hj X.P (fun x hx =>
    show X.P.val *ᵥ x ∈ g.mulVecLin.ker from hg.symm ▸
      (show X.P.val *ᵥ x ∈ X.dRSub S from ⟨_,hf' x hx,rfl⟩))
  choose T ht using fun i => epi_gl hi hi (X.T i) (fun x hx =>
    show _ ∈ f.mulVecLin.ker from hf.symm ▸ hs.stable i (hf' x hx))
  refine ⟨.of _,⟨P,T⟩,f,⟨rf,?_,fun i => (ht i).symm⟩,hi,hf⟩
  change IsRationalPoint K (P.val * f * (X.P⁻¹).val)
  rw [hp,Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  exact rg

lemma comap_sub {Z : RSys K HT m} {f} (h : Z.IsHom X f) (hs : X.IsSub S) :
    Z.IsSub (S.comap f.mulVecLin) := by
  have hsub : Z.dRSub (S.comap f.mulVecLin) =
      (X.dRSub S).comap (Z.dR X f).mulVecLin := by
    ext y
    obtain ⟨x,rfl⟩ := (glLinear Z.P).surjective y
    have hfx : Z.dR X f *ᵥ glLinear Z.P x = glLinear X.P (f *ᵥ x) := by
      rw [RSys.dR,glLinear_apply,glLinear_apply,← mulVec_mulVec,mulVec_mulVec x,
        Units.inv_mul,one_mulVec,← mulVec_mulVec]
    rw [Submodule.mem_comap, mulVecLin_apply, hfx]
    constructor
    · rintro ⟨u,hu,he⟩
      have : u = x := (glLinear Z.P).injective he
      subst u
      exact ⟨_,hu,rfl⟩
    · rintro ⟨v,hv,he⟩
      have : v = f *ᵥ x := (glLinear X.P).injective he
      subst v
      exact ⟨_,hv,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro σ hσ x hx
    change f *ᵥ twist σ x ∈ S
    rw [← h.rat σ hσ, ← twist_matrix_mulVec]
    exact hs.defined σ hσ hx
  · rw [hsub]
    intro σ hσ x hx
    change Z.dR X f *ᵥ twist σ x ∈ X.dRSub S
    rw [← h.rat_dR σ hσ, ← twist_matrix_mulVec]
    exact hs.defined_dR σ hσ hx
  · intro i x hx
    change f *ᵥ ((Z.T i).val *ᵥ x) ∈ S
    rw [mulVec_mulVec, h.comm, ← mulVec_mulVec]
    exact hs.stable i hx

end PeriodFactor.Numbers.Arch
