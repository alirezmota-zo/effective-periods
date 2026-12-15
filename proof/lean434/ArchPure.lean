import ArchAction
import BlockPair

/-! A pure comparison system and its ordinary Tate polarization give the
one-parameter polarization needed by the orbit argument. -/
noncomputable section
namespace PeriodFactor.Numbers.Arch
open OAI.NumberTheory.Transcendence.Groups Matrix PeriodFactor.OrbitDegree
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys K HT n} {w : ℤ}

def two : ℂˣ := Units.mk0 2 (by norm_num)
def param : HT := (two,1)
def cc : GalC := Complex.conjAe.toRingEquiv

def action (X : RSys K HT n) (i : GalC) : GL n ℂ := twist i (X.T param)

lemma action_one : action X 1 = X.T param := twist_refl _

lemma eigen_weil (hw : X.PureWeight id w) (he : ⨆ i, X.hodgePiece id i = ⊤)
    {x : n → ℂ} {z : ℂ} (hx : (X.T param).val *ᵥ x = z • x) :
    ∃ r : ℂ, (X.T weilParam).val *ᵥ x = r • x := by
  let f : Module.End ℂ (n → ℂ) := (X.T param).val.mulVecLin
  let g : Module.End ℂ (n → ℂ) := (X.T weilParam).val.mulVecLin
  let V := ⨆ a : ℂ, ⨆ _ : a ≠ z, f.eigenspace a
  let p := Function.invFun (fun a : ℤ => (2:ℂ) ^ a) z
  let r := hodgeChar (p, w-p) weilParam
  have span : ⊤ ≤ (f.eigenspace z ⊓ g.eigenspace r) ⊔ V := by
    rw [← he]
    refine iSup_le fun i => ?_
    by_cases hi : w = i.1 + i.2
    · have hμ : X.hodgePiece id i ≤ f.eigenspace ((2:ℂ) ^ i.1) := by
        intro v hv
        rw [Module.End.mem_eigenspace_iff]
        simpa only [id_eq, param, hodgeChar_apply, Units.val_one, _root_.one_zpow, mul_one] using!
          RSys.mem_hodgePiece.mp hv param
      by_cases hz : (2:ℂ)^i.1 = z
      · have hp : p = i.1 := by
          unfold p
          rw [← hz]
          exact Function.leftInverse_invFun
            (zpow_right_strictMono₀ (one_lt_two : (1:ℂ) < 2)).injective _
        rw [hz] at hμ
        apply le_sup_of_le_left
        refine le_inf hμ fun v hv => Module.End.mem_eigenspace_iff.mpr ?_
        have hpair : (p, w-p) = i := Prod.ext hp (show w-p = i.2 by omega)
        unfold r
        rw [hpair]
        exact RSys.mem_hodgePiece.mp hv weilParam
      · exact le_sup_of_le_right (le_iSup₂_of_le _ hz hμ)
    · rw [hw.hodgePiece_eq_bot hi]
      exact bot_le
  obtain ⟨y,⟨hy,hy'⟩,u,hu,eq⟩ := Submodule.mem_sup.mp (span (Submodule.mem_top (x := x)))
  have hu' : u ∈ f.eigenspace z := by
    simpa only [← eq, add_sub_cancel_left] using
      (f.eigenspace z).sub_mem (Module.End.mem_eigenspace_iff.mpr hx) hy
  have : u = 0 := Submodule.disjoint_def.mp (f.eigenspaces_iSupIndep z) u hu' hu
  rw [this,add_zero] at eq
  exact ⟨r, eq ▸ Module.End.mem_eigenspace_iff.mp hy'⟩

lemma similitude {B : Matrix n n ℂ}
    (hb : X.IsPolarization weilParam ((archTate K).linePow (-w)) B)
    (i : GalC) (x y : n → ℂ) :
    ((action X i).val *ᵥ x) ⬝ᵥ (B *ᵥ ((action X i).val *ᵥ y)) =
      (2:ℂ)^w * (x ⬝ᵥ (B *ᵥ y)) := by
  have h := hb.isHom.comm param
  rw [RSys.lineTwist_T, RSys.linePow_T, map_zpow, gl1_archTate_T,
      RSys.dual_T, gl_smul_val] at h
  have ht := congrArg (twist i) h
  have hw : ((((param.1 * param.2)⁻¹ ^ (-w) : ℂˣ)) : ℂ) = (2:ℂ)^w := by
    simp [param,two,Units.val_zpow_eq_zpow_val]
  rw [hw, Matrix.smul_mul, twist_matrix_mul, hb.isHom.rat i (.rat _)] at ht
  have sm (A : Matrix n n ℂ) : twist i ((2:ℂ)^w • A) = (2:ℂ)^w • twist i A := by
    ext a b
    change i ((2:ℂ)^w * A a b) = (2:ℂ)^w * i (A a b)
    rw [map_mul, map_zpow₀, show i 2 = 2 by rw [one_add_one_eq_two.symm, map_add, map_one]]
  rw [sm, twist_matrix_mul, hb.isHom.rat i (.rat _), glDual_val, twist_matrix_transpose,
    show twist i ((X.T param)⁻¹).val = ((action X i)⁻¹).val from congrArg Units.val (twist_inv i (X.T param))] at ht
  have he : B * (action X i).val = (2:ℂ)^w • ((glDual (action X i)).val * B) := ht
  rw [mulVec_mulVec, he, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_comm,
      dotProduct_glDual_mulVec, dotProduct_comm, smul_eq_mul]

def purePolar {B : Matrix n n ℂ}
    (hw : X.PureWeight id w) (he : ⨆ i, X.hodgePiece id i = ⊤)
    (hb : X.IsPolarization weilParam ((archTate K).linePow (-w)) B) :
    Polarized GalC (n → ℂ) cc where
  invol := RingEquiv.ext fun z => rfl
  T i := glLinear (action X i)
  s i := twistAddEquiv i
  C := (starLinearEquiv ℂ).toLinearMap
  conj _ := rfl
  twist i j x := by
    change (twist (j.trans i) (X.T param)).val *ᵥ twist i x =
      twist i ((twist j (X.T param)).val *ᵥ x)
    rw [twist_trans, twist_matrix_mulVec]
    rfl
  B := B.mulVecLin.dualMap.comp (dotProductEquiv ℂ n).toLinearMap
  r := (2:ℂ)^w
  sim := similitude hb
  definite x hx z e := by
    rw [action_one] at e
    obtain ⟨r,hr⟩ := eigen_weil hw he e
    have hp := (hb.pos hx).ne'
    rw [hr, mulVec_smul, dotProduct_smul] at hp
    change star x ⬝ᵥ (B *ᵥ x) ≠ 0
    exact fun hz => hp (by rw [hz,smul_zero])

end PeriodFactor.Numbers.Arch
