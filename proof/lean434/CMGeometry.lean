import OAI.NumberTheory.Transcendence.Exponential.CM.Basis
import CMAllParams
import ObservedMixed
import BlockSpectrum
import ClosedBridge
import CoordsBridge
import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

noncomputable section
namespace PeriodFactor.Numbers.CMGeometry
open Matrix Galois OrbitRead NumberField HodgeWords NumericalBridge
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

variable {I ι : Type} [Fintype ι] [DecidableEq ι]
  {K : IntermediateField ℚ k} [NumberField K] {m : Places K → ℕ}
  {dir : Γ → I} {label : I → Γ}

open OAI.NumberTheory.Transcendence.Exponential

/-! ## Commutants in the upstream rational algebraic group -/

def central (A : Matrix ι ι ℂ) : Subgroup (Matrix ι ι ℂ)ˣ where
  carrier := {g | A * g.val = g.val * A}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change A * (x.val * y.val) = x.val * y.val * A
    change A * x.val = x.val * A at hx
    change A * y.val = y.val * A at hy
    rw [← mul_assoc,hx,mul_assoc,hy,mul_assoc]
  inv_mem' := by
    intro x hx
    change A * (x⁻¹).val = (x⁻¹).val * A
    change A * x.val = x.val * A at hx
    apply x.isUnit.mul_left_inj.mp
    rw [mul_assoc,Units.inv_mul,mul_one,mul_assoc,hx,← mul_assoc,Units.inv_mul,one_mul]

private theorem entry_coord (i j : ι) :
    (fun g : (Matrix ι ι ℂ)ˣ => g.val i j) ∈ Preaffine.coords ((Matrix ι ι ℂ)ˣ) := by
  rw [coords_eq]
  exact Algebra.subset_adjoin ⟨(false,i,j),rfl⟩

theorem central_closed (A : Matrix ι ι ℂ) :
    ZClosed (central A : Set (Matrix ι ι ℂ)ˣ) := by
  let C := Preaffine.coords ((Matrix ι ι ℂ)ˣ)
  letI := zariski ((Matrix ι ι ℂ)ˣ)
  apply isClosed_of_closure_subset
  intro g hg
  change A * g.val = g.val * A
  apply Matrix.ext
  intro i j
  let f (u : (Matrix ι ι ℂ)ˣ) := (A * u.val) i j - (u.val * A) i j
  have hf : f ∈ C := by
    have e : f = (∑ a, A i a • (fun u : (Matrix ι ι ℂ)ˣ => u.val a j)) -
        ∑ a, A a j • (fun u : (Matrix ι ι ℂ)ˣ => u.val i a) := by
      funext u
      simp [f,Matrix.mul_apply,Finset.sum_apply,mul_comm]
    rw [e]
    exact C.sub_mem (C.sum_mem fun a _ => C.smul_mem (entry_coord a j) _)
      (C.sum_mem fun a _ => C.smul_mem (entry_coord i a) _)
  apply sub_eq_zero.mp
  apply (NumericalBridge.mem_closure.mp hg) ⟨f,hf⟩
  intro u hu
  change A * u.val = u.val * A at hu
  change f u = 0
  exact sub_eq_zero.mpr (congrArg (fun M => M i j) hu)

theorem central_rat {A : Matrix ι ι ℂ} (hr : IsRationalPoint ℚ A) :
    DefinedOver ℚ (central A : Set (Matrix ι ι ℂ)ˣ) := by
  intro σ hσ u hu
  change A * u.val = u.val * A at hu
  change A * u.val.map σ.toRingHom = u.val.map σ.toRingHom * A
  have hA : A.map σ.toRingHom = A := hr σ hσ
  simpa only [Matrix.map_mul,hA] using congrArg (fun M => Matrix.map M σ.toRingHom) hu

theorem comm_of_hom {Y : RSys qbar HT ι} {A : Matrix ι ι ℂ} (ha : Y.IsHom Y A)
    {u : (Matrix ι ι ℂ)ˣ} (hu : u ∈ Y.group) : A * u.val = u.val * A := by
  suffices Y.group ≤ central A from this hu
  apply Y.group_le (central_closed A) (central_rat ha.rat) ha.comm
  intro σ hσ
  let Q := twist σ Y.P
  have hA : A.map σ.toRingHom = A := ha.rat σ (by intro z; simp)
  have eq := ha.rat_dR σ hσ
  change (Y.P.val * A * (Y.P⁻¹).val).map σ.toRingHom = Y.P.val * A * (Y.P⁻¹).val at eq
  rw [Matrix.map_mul,Matrix.map_mul,hA] at eq
  change Q.val * A * (Q⁻¹).val = _ at eq
  have h := congrArg (fun M => (Y.P⁻¹).val * M * Q.val) eq
  change A * ((Y.P⁻¹).val * Q.val) = (Y.P⁻¹).val * Q.val * A
  simpa only [← mul_assoc,Units.inv_mul,one_mul,
    mul_assoc _ (Q⁻¹).val Q.val, mul_one] using h.symm


private theorem regular_left (A : (Matrix ι ι ℂ)ˣ) :
    Regular (fun B : (Matrix ι ι ℂ)ˣ => A * B) := by
  let C := Preaffine.coords ((Matrix ι ι ℂ)ˣ)
  change Preaffine.coords ((Matrix ι ι ℂ)ˣ) ≤ C.comap (functionPull (fun B => A * B))
  rw [coords_eq]
  apply Algebra.adjoin_le
  rintro _ ⟨⟨r,i,j⟩,rfl⟩
  cases r
  · change (fun B : (Matrix ι ι ℂ)ˣ => (A.val * B.val) i j) ∈ C
    rw [show (fun B : (Matrix ι ι ℂ)ˣ => (A.val * B.val) i j) =
        ∑ a, A.val i a • (fun B : (Matrix ι ι ℂ)ˣ => B.val a j) by
          funext B; simp [Matrix.mul_apply,Finset.sum_apply]]
    exact C.sum_mem fun a _ => C.smul_mem (entry_coord a j) _
  · change (fun B : (Matrix ι ι ℂ)ˣ => ((A * B)⁻¹).val i j) ∈ C
    rw [show (fun B : (Matrix ι ι ℂ)ˣ => ((A * B)⁻¹).val i j) =
        ∑ a, (A⁻¹).val a j • (fun B : (Matrix ι ι ℂ)ˣ => (B⁻¹).val i a) by
          funext B
          simp [Matrix.mul_apply,Finset.sum_apply,_root_.mul_inv_rev,mul_comm]]
    apply C.sum_mem
    intro a _
    apply C.smul_mem
    unfold C
    rw [coords_eq]
    exact Algebra.subset_adjoin ⟨(true,i,a),rfl⟩

/-- Any left motion preserving all polynomial relations on the inverse
comparison belongs to the upstream comparison group. Only the inclusion
of the comparison locus in the torsor is used. -/
theorem orbit_le_group {Ω : Type*} (X : RSys qbar Ω ι) {G : Subgroup (Matrix ι ι ℂ)ˣ}
    (h : FiniteMotion.MatrixOrbit k (X.P⁻¹).val G) : G ≤ X.group := by
  intro u hu
  have hv : (u * X.P⁻¹)⁻¹ ∈ zClosureOver k {X.P} := by
    rw [closure_iff,glEntries_inverse_iff,inv_inv]
    exact h.generic _ hu
  have hw : X.P⁻¹ * (u * X.P⁻¹)⁻¹ ∈ zClosure (X.group : Set (Matrix ι ι ℂ)ˣ) := by
    apply NumericalBridge.mem_closure.mpr
    intro f hf
    refine (NumericalBridge.mem_closure.mp hv) ⟨_,regular_left X.P⁻¹ f.prop⟩ ?_
    intro g hg
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hg
    obtain ⟨hs,hs'⟩ := Set.mem_iUnion.mp hσ
    rcases hs' with ⟨a,ha,rfl⟩
    obtain rfl : a = X.P := ha
    exact hf _ (X.jump_mem_group hs)
  have H := X.zClosed_group
  letI := zariski ((Matrix ι ι ℂ)ˣ)
  change IsClosed (X.group : Set (Matrix ι ι ℂ)ˣ) at H
  unfold zClosure at hw
  rw [H.closure_eq,_root_.mul_inv_rev,inv_inv,inv_mul_cancel_left] at hw
  exact X.group.inv_mem_iff.mp hw

/-- The elementary weight condition gives the upstream notion of a CM type. -/
def asType (hm : CM.Weight placeConj 1 m) : CMType K where
  carrier := {x | m x.toRatAlgHom = 1}
  star_mem_iff_carrier x := by
    change m (placeConj x.toRatAlgHom) = 1 ↔ ¬ m x.toRatAlgHom = 1
    have := hm x.toRatAlgHom
    omega

omit [NumberField K] in
theorem weight (hm : CM.Weight placeConj 1 m) (x : Places K) :
    (asType hm).weight x.toRingHom = cmSign m x := by
  unfold cmSign CMType.weight
  split
  · next h => exact (if_pos (show m x = 1 from h)).symm
  · next h => exact (if_neg (show m x ≠ 1 from h)).symm

def J (b : Module.Basis ι ℚ K) (hm : CM.Weight placeConj 1 m) :=
  (CMType.structureMatrix b (asType hm)).map Complex.ofReal

theorem pure (b : Module.Basis ι ℚ K) (hm : CM.Weight placeConj 1 m) (x : Places K) :
    J b hm *ᵥ (x ∘ b) = cmSign m x • (x ∘ b) := by
  rw [← weight hm x]
  exact CMType.basis_pure_structureMatrix b (asType hm) x.toRingHom

theorem square (b : Module.Basis ι ℚ K) (hm : CM.Weight placeConj 1 m) :
    J b hm ^ 2 = -1 := by
  rw [sq]
  exact CMType.sq_eq_neg_one_iff_map.mp
    (CMType.sq_of_basis_pure b (CMType.basis_pure_structureMatrix b _))


def two : ℂˣ := Units.mk0 2 (by norm_num)

/-- Formula of AGp.Frame.Model.rotation in homological coordinates. -/
def Rotation (X : RSys qbar HT ι) (b : Module.Basis ι ℚ K)
    (hm : CM.Weight placeConj 1 m) : Prop :=
  ∀ t : HT, (X.T t).val =
    (((t.1 : ℂ)⁻¹ + (t.2 : ℂ)⁻¹) / 2) • (1 : Matrix ι ι ℂ) +
    (((t.1 : ℂ)⁻¹ - (t.2 : ℂ)⁻¹) / (2 * Complex.I)) • J b hm

/-- CM multiplications descend on the de Rham side. -/
def Descends (X : RSys qbar HT ι) (b : Module.Basis ι ℚ K) : Prop :=
  ∀ r : K, IsRationalPoint qbar (X.dR X ((dualAction b r).map Rat.cast))

variable {X : RSys qbar HT ι} {b : Module.Basis ι ℚ K} {hm : CM.Weight placeConj 1 m}

theorem dual_comm (rot : Rotation X b hm) (r : K) (t : HT) :
    ((dualAction b r).map Rat.cast)ᵀ * (X.dual.T t).val =
      (X.dual.T t).val * ((dualAction b r).map Rat.cast)ᵀ := by
  let A : Matrix ι ι ℂ := (dualAction b r).map Rat.cast
  have hc : A * J b hm = J b hm * A := by
    have hj : J b hm ∈ (CMType.spectral b).range :=
      ⟨_,(CMType.basis_pure_iff_spectral b _).mp
        (CMType.basis_pure_structureMatrix b (asType hm))⟩
    exact (CMType.commute_iff_mem_range b _).mpr hj r
  have he : A * (X.T t).val = (X.T t).val * A := by
    rw [rot,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      one_mul,mul_one,hc]
  have h : ((X.T t)⁻¹).val * A = A * ((X.T t)⁻¹).val := by
    apply (X.T t).isUnit.mul_left_inj.mp
    rw [mul_assoc,he,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,Units.inv_mul,mul_one]
  change Aᵀ * ((X.T t)⁻¹).valᵀ = ((X.T t)⁻¹).valᵀ * Aᵀ
  rw [← transpose_mul, ← transpose_mul, h]

theorem dual_hom (rot : Rotation X b hm) (dr : Descends X b) (r : K) :
    X.dual.IsHom X.dual (((dualAction b r).map Rat.cast)ᵀ) := by
  let A : Matrix ι ι ℂ := (dualAction b r).map Rat.cast
  constructor
  · intro σ _
    change Aᵀ.map σ.toRingHom = Aᵀ
    ext i j
    simp [A]
  · have e : X.dual.dR X.dual Aᵀ = (X.dR X A)ᵀ := by
      simp only [RSys.dR, RSys.dual_P, glDual_val, glDual_inv_val, transpose_mul,
        Matrix.mul_assoc]
    intro σ hs
    change (X.dual.dR X.dual Aᵀ).map σ.toRingHom = _
    rw [e,transpose_map]
    exact congrArg Matrix.transpose (dr r σ hs)
  · exact dual_comm rot r

theorem spectral_transpose (rot : Rotation X b hm) (dr : Descends X b)
    {u : (Matrix ι ι ℂ)ˣ} (hu : u ∈ X.dual.group) :
    u.valᵀ ∈ (CMType.spectral b).range := by
  apply (CMType.commute_iff_mem_range b _).mp
  intro r
  have h := congrArg Matrix.transpose (comm_of_hom (dual_hom rot dr r) hu)
  rw [transpose_mul,transpose_mul,transpose_transpose] at h
  exact h.symm

theorem abelian (rot : Rotation X b hm) (dr : Descends X b)
    {u v : (Matrix ι ι ℂ)ˣ} (hu : u ∈ X.dual.group) (hv : v ∈ X.dual.group) :
    u * v = v * u := by
  obtain ⟨d,hd⟩ := spectral_transpose rot dr hu
  obtain ⟨e,he⟩ := spectral_transpose rot dr hv
  apply Units.ext
  apply Matrix.transpose_injective
  rw [Units.val_mul,Units.val_mul,transpose_mul,transpose_mul,← hd,← he,← map_mul,← map_mul,
    mul_comm]

/-- No normalisation of the dual at two is required. -/
theorem dual (rot : Rotation X b hm) :
    (X.dual.T (two,1)).valᵀ * rotate (J b hm) (2:ℂ)⁻¹ = 1 := by
  have h : (X.T (two,1)).val = rotate (J b hm) (2:ℂ)⁻¹ := by
    rw [rot]
    simp [two,rotate]
  rw [RSys.dual_T,glDual_val,transpose_transpose,← h,Units.inv_mul]

theorem eval_two (rot : Rotation X b hm) :
    (X.dual.T (two,1)).valᵀ =
      CMType.spectral b (fun x => (2:ℂ) ^ m x.toRatAlgHom) := by
  symm
  apply (CMType.spectral_eq_iff b).mpr
  intro x
  rw [mulVec_transpose]
  exact CMLeft.dual_eigen _ _ _ _ (by have := hm x.toRatAlgHom; omega)
    (pure b hm x.toRatAlgHom) (dual rot)


/-- A lift used in the polarised system and the canonical lift need agree
only on algebraic numbers. At two, the dual matrix is algebraic. -/
theorem twist_eq (rot : Rotation X b hm) (σ : GalC) (γ : Γ)
    (hs : ∀ z : k, σ (γ z) = algebraMap k ℂ z) :
    (X.dual.T (two,1)).val.map σ = (X.dual.T (two,1)).val.map (cmLift γ) := by
  have hk (z : k) : σ (algebraMap k ℂ z) = cmLift γ (algebraMap k ℂ z) := by
    obtain ⟨w,rfl⟩ := (liftΓ γ).surjective z
    exact (hs w).trans (cmLift_apply γ w).symm
  have he (x : K →+* ℂ) : σ.toRingHom.comp x = (cmLift γ).toRingHom.comp x := by
    obtain ⟨δ,hδ⟩ := restrict_surjective K x.toRatAlgHom
    apply RingHom.ext
    intro z
    change σ (x.toRatAlgHom z) = cmLift γ (x.toRatAlgHom z)
    rw [← hδ]
    exact hk (liftΓ δ z.val)
  apply Matrix.transpose_injective
  rw [← transpose_map,← transpose_map,eval_two rot]
  let e := fun x : K →+* ℂ => (2:ℂ)^m (((cmLift γ).symm.toRingHom.comp x).toRatAlgHom)
  have e1 (x : K →+* ℂ) : e ((cmLift γ).toRingHom.comp x) = (2:ℂ)^m x.toRatAlgHom := by
    have eq : (cmLift γ).symm.toRingHom.comp ((cmLift γ).toRingHom.comp x) = x := by
      ext; simp
    unfold e
    rw [eq]
  refine (CMType.map_spectral b σ (e := e) (fun x => ?_)).trans
    (CMType.map_spectral b (cmLift γ) (e := e) (fun x => ?_)).symm
  · rw [he,e1,map_pow,map_ofNat]
  · rw [e1,map_pow,map_ofNat]

/-- Occurrence of a marked CM homology system in the block family.
The block is the dual system. Its original polarised operators use
arbitrary lifts to the complex numbers. -/
structure Marked {B : Block I} (D : BlockGeometry B dir label)
    (hm : CM.Weight placeConj 1 m) where
  b : Module.Basis B.ι ℚ K
  X : RSys qbar HT B.ι
  period : (X.dual.P⁻¹).val = B.B.map P.val
  rotation : Rotation X b hm
  descent : Descends X b
  original : ∀ h : D.polar.H, ∃ σ : GalC,
    (∀ z : k, σ (algebraMap k ℂ z) = algebraMap k ℂ (D.polar.restrict h z)) ∧
    D.polar.U h = twist σ (X.dual.T (two,1))

variable {B : Block I} {D : BlockGeometry B dir label}

namespace Marked

theorem comm (M : Marked D hm) {u v : (Matrix B.ι B.ι ℂ)ˣ}
    (hu : u ∈ B.G) (hv : v ∈ B.G) : u * v = v * u := by
  have le : B.G ≤ M.X.dual.group :=
    orbit_le_group _ (by rw [M.period]; exact B.orbit)
  exact abelian M.rotation M.descent (le hu) (le hv)

theorem clean (M : Marked D hm) (i : I) (u : (Matrix B.ι B.ι ℂ)ˣ)
    (h : ∃ y ∈ B.G, u = y * B.g i * y⁻¹) : u = B.g i := by
  obtain ⟨y,hy,rfl⟩ := h
  rw [M.comm hy (B.mem i),mul_inv_cancel_right]

theorem act (M : Marked D hm) (i : I) :
    (B.g i).val = (M.X.dual.T (two,1)).val.map (cmLift (label i)) := by
  rw [M.clean _ _ (D.same i)]
  obtain ⟨h,hh⟩ := D.polar.onto (liftΓ (label i))⁻¹
  have e := M.clean _ _ (D.recover h)
  rw [hh,inv_inv,embed_lift] at e
  obtain ⟨σ,hσ,hU⟩ := M.original h
  rw [← e,hU]
  apply twist_eq M.rotation σ (label i)
  intro z
  have t := hσ (liftΓ (label i) z)
  rw [hh] at t
  change σ (label i z) =
    algebraMap k ℂ ((liftΓ (label i)).symm (liftΓ (label i) z)) at t
  rwa [AlgEquiv.symm_apply_apply] at t

theorem nz (M : Marked D hm) : (M.b : B.ι → K) ≠ 0 := by
  intro h
  let x := (restrict K inclusion).toRingHom
  apply comp_basis_ne_zero M.b x
  rw [h]
  funext i
  exact map_zero x

end Marked

variable {A : Blocks I}

def Cover (D : ∀ j, BlockGeometry (A.R j) dir label) : Prop :=
  ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ (m : Places K → ℕ) (hm : CM.Weight placeConj 1 m),
      ∃ j : A.J, Nonempty (Marked (D j) hm)

theorem comparisons (D : ∀ j, BlockGeometry (A.R j) dir label) (C : Cover D) :
    CMComparisons A label := by
  intro K _ _ m hm
  obtain ⟨j,⟨M⟩⟩ := C K m hm
  exact ⟨j,M.b,J M.b hm,(M.X.dual.T (two,1)).val,M.nz,pure M.b hm,dual M.rotation,M.act⟩

end PeriodFactor.Numbers.CMGeometry
#print axioms PeriodFactor.Numbers.CMGeometry.orbit_le_group
#print axioms PeriodFactor.Numbers.CMGeometry.abelian
#print axioms PeriodFactor.Numbers.CMGeometry.twist_eq
#print axioms PeriodFactor.Numbers.CMGeometry.comparisons

