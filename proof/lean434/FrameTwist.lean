import CompatibleBase
import FrameGroup
import ArchRestrict
import Mathlib.Tactic.Group
import PeriodFactor.GaloisSeparation
import PeriodFactor.GaloisDescent

/-!
# Galois twists of algebraic right motions

At an algebraic point p of the comparison torsor, a right motion d corresponds to
p d p⁻¹ in the rational left group. Applying a Galois automorphism there and
transporting back yields a new algebraic right motion. The chosen extension to
the complex numbers is used only to prove membership.
-/

noncomputable section
namespace NumericalBridge.Frame
open PeriodFactor.Numbers PeriodFactor.Numbers.Galois PeriodFactor.FiniteMotion
open ReflectionPoint OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {F S L : Frame} {e : S.ι ↪ L.ι}

theorem Base.toLeft (p : F.Base) (d : F.Mot) :
    ∃ g ∈ F.X.group, (g : Matrix F.ι F.ι ℂ) =
      (p.val * d.val * p.val⁻¹).map (algebraMap k ℂ) := by
  obtain ⟨a, ha, ea⟩ := F.orbit.lift p.val p.property.2 p.property.1
  let q := p.act d
  obtain ⟨b, hb, eb⟩ := F.orbit.lift q.val q.property.2 q.property.1
  refine ⟨b * a⁻¹, F.X.group.mul_mem hb (F.X.group.inv_mem ha), ?_⟩
  have hu : IsUnit (p.val.map (algebraMap k ℂ)) := by
    rw [← ea]
    exact a.isUnit.mul F.orbit.unit
  apply hu.mul_left_inj.mp
  rw [← Matrix.map_mul, p.val.nonsing_inv_mul_cancel_right _ (p.val.isUnit_iff_isUnit_det.mp p.property.1)]
  rw [← ea, Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (a⁻¹).val, Units.inv_mul,
    Matrix.one_mul]
  exact eb

theorem Base.fromLeft (p : F.Base) {A : Matrix F.ι F.ι k}
    (h : ∃ g ∈ F.X.group, (g : Matrix F.ι F.ι ℂ) = A.map (algebraMap k ℂ)) :
    Right F.B F.X.group ((p.val⁻¹ * A * p.val).map (algebraMap k ℂ)) := by
  obtain ⟨a, ha, ea⟩ := F.orbit.lift p.val p.property.2 p.property.1
  obtain ⟨g, hg, eg⟩ := h
  refine ⟨a⁻¹ * g * a, F.X.group.mul_mem (F.X.group.mul_mem (F.X.group.inv_mem ha) hg) ha, ?_⟩
  apply a.isUnit.mul_right_inj.mp
  rw [← Matrix.mul_assoc, ← Units.val_mul, ← mul_assoc, mul_inv_cancel_left,
    Units.val_mul, Matrix.mul_assoc, ea, eg, ← Matrix.map_mul, ← Matrix.mul_assoc, ea,
    ← Matrix.map_mul, ← Matrix.mul_assoc, p.val.mul_nonsing_inv_cancel_left _
      (p.val.isUnit_iff_isUnit_det.mp p.property.1)]

theorem Base.twistedLeft (p : F.Base) (σ : k ≃ₐ[ℚ] k) (d : F.Mot) :
    ∃ g ∈ F.X.group, (g : Matrix F.ι F.ι ℂ) =
      ((p.val * d.val * p.val⁻¹).map σ).map (algebraMap k ℂ) := by
  obtain ⟨g, hg, eg⟩ := p.toLeft d
  obtain ⟨τ, hτ⟩ := extend_algebraic_aut σ
  have hfix : Fixes τ.toRingEquiv ℚ := by
    intro r
    simp
  refine ⟨twist τ.toRingEquiv g, F.X.definedOver_group _ hfix hg, ?_⟩
  change (g : Matrix F.ι F.ι ℂ).map τ = _
  rw [eg]
  exact Matrix.ext fun i j => hτ _

def Base.twist (p : F.Base) (σ : k ≃ₐ[ℚ] k) (d : F.Mot) : F.Mot := by
  refine ⟨p.val⁻¹ * (p.val * d.val * p.val⁻¹).map σ * p.val, ?_,
    p.fromLeft (p.twistedLeft σ d)⟩
  have hi := Matrix.isUnit_nonsing_inv_iff.mpr p.property.1
  have hj := (p.property.1.mul d.property.1).mul hi
  exact (hi.mul (hj.map σ.toRingEquiv.toRingHom.mapMatrix)).mul p.property.1

theorem Base.twist_val (p : F.Base) (σ : k ≃ₐ[ℚ] k) (d : F.Mot) :
    (p.twist σ d).val = p.val⁻¹ * (p.val * d.val * p.val⁻¹).map σ * p.val := rfl

@[simp] theorem Base.twist_id (p : F.Base) (d : F.Mot) : p.twist 1 d = d := by
  apply Subtype.ext
  have h := p.val.isUnit_iff_isUnit_det.mp p.property.1
  change p.val⁻¹ * (p.val * d.val * p.val⁻¹) * p.val = d.val
  rw [Matrix.mul_assoc, p.val.nonsing_inv_mul_cancel_right _ h,
    p.val.nonsing_inv_mul_cancel_left _ h]

def Base.directed (p : F.Base) (γ : Γ) (d : F.Mot) : F.Mot :=
  p.twist (liftΓ γ).symm d

@[simp] theorem Base.directed_inclusion (p : F.Base) (d : F.Mot) :
    p.directed inclusion d = d := by
  have he : liftΓ inclusion = 1 := by ext z; rfl
  unfold Base.directed
  rw [he]
  exact p.twist_id d

theorem Base.twist_left (p : F.Base) (σ : k ≃ₐ[ℚ] k) (d : F.Mot) :
    p.val * (p.twist σ d).val * p.val⁻¹ = (p.val * d.val * p.val⁻¹).map σ := by
  have h := p.val.isUnit_iff_isUnit_det.mp p.property.1
  rw [p.twist_val, ← Matrix.mul_assoc p.val, p.val.mul_nonsing_inv_cancel_left _ h,
    p.val.mul_nonsing_inv_cancel_right _ h]

theorem Includes.cut_twist (h : S.Includes L e) (p : L.Base) (σ : k ≃ₐ[ℚ] k) (d : L.Mot) :
    h.cut (p.twist σ d) = (h.cutBase p).twist σ (h.cut d) := by
  have eq := congrArg (fun M : Matrix L.ι L.ι k => M.submatrix e e) (p.twist_left σ d)
  try dsimp only at eq
  rw [restrict_mul _ _ _ (h.base_inv_outside p), restrict_mul _ _ _ (h.down _).2,
    Matrix.submatrix_map, restrict_mul _ _ _ (h.base_inv_outside p),
    restrict_mul _ _ _ (h.down _).2, h.base_inv_inside] at eq
  apply Mot.ext
  apply (h.cutBase p).property.1.mul_right_inj.mp
  apply (Matrix.isUnit_nonsing_inv_iff.mpr (h.cutBase p).property.1).mul_left_inj.mp
  rw [Base.twist_left]
  exact eq

theorem Includes.cut_directed (h : S.Includes L e) (p : L.Base) (γ : Γ) (d : L.Mot) :
    h.cut (p.directed γ d) = (h.cutBase p).directed γ (h.cut d) :=
  h.cut_twist p _ d

#print axioms Base.twist
#print axioms Base.directed_inclusion
#print axioms Includes.cut_directed


/-- The finite test includes all conjugates of the finitely many matrix entries,
since the embeddings act through their *inverse* automorphisms. -/
theorem Base.local_dir (p : F.Base) (d : F.Mot) :
    ∃ s : Finset k, ∀ γ δ : Γ, (∀ z ∈ s, γ z = δ z) → p.directed γ d = p.directed δ d := by
  classical
  choose S hS using finite_stable_orbit (fun _ => 0)
  let A := p.val * d.val * p.val⁻¹
  let s := Finset.univ.biUnion fun ij : F.ι × F.ι => S (A ij.1 ij.2)
  refine ⟨s, fun γ δ he => ?_⟩
  have hA : A.map (liftΓ γ).symm = A.map (liftΓ δ).symm := by
    refine Matrix.ext fun i j => ?_
    let z := (liftΓ γ).symm (A i j)
    have hz : z ∈ s := Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _,
        (hS _ _).mpr ⟨(liftΓ γ).symm, fun _ => rfl, rfl⟩⟩
    have heq : liftΓ γ z = liftΓ δ z := Subtype.ext (he z hz)
    change (liftΓ γ).symm (A i j) = (liftΓ δ).symm (A i j)
    apply (liftΓ δ).injective
    exact heq.symm.trans ((AlgEquiv.apply_symm_apply _ _).trans
      (AlgEquiv.apply_symm_apply _ _).symm)
  apply Mot.ext
  unfold Base.directed
  rw [Base.twist_val, Base.twist_val, hA]

/-- Conjugation by a comparison lift transports the actual left representative
to the algebraic left matrix. -/
theorem Base.rep_left (p : F.Base) (d : F.Mot) {a : (Matrix F.ι F.ι ℂ)ˣ}
    (ea : a.val * F.B = p.val.map (algebraMap k ℂ)) :
    (a * (Mot.rep F d).val * a⁻¹).val = (p.val * d.val * p.val⁻¹).map (algebraMap k ℂ) := by
  have hu : IsUnit (p.val.map (algebraMap k ℂ)) := by
    rw [← ea]
    exact a.isUnit.mul F.orbit.unit
  apply hu.mul_left_inj.mp
  rw [← Matrix.map_mul, p.val.nonsing_inv_mul_cancel_right _
    (p.val.isUnit_iff_isUnit_det.mp p.property.1)]
  rw [← ea, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_right]
  change (a * d.left.val).val * F.B = _
  rw [Units.val_mul, Matrix.mul_assoc, d.acts, ← Matrix.mul_assoc,
    ea, Matrix.map_mul]

/-- A complex field twist at the inverse restriction index has the same
conjugated representative as its algebraic restriction. -/
theorem Base.twist_rep (p : F.Base) (d : F.Mot) {a : (Matrix F.ι F.ι ℂ)ˣ}
    (ea : a.val * F.B = p.val.map (algebraMap k ℂ)) (σ : GalC) :
    OAI.NumberTheory.Transcendence.Groups.twist σ (a * (Mot.rep F d).val * a⁻¹) =
      a * (Mot.rep F (p.directed (embed ((Arch.restrict σ)⁻¹)) d)).val * a⁻¹ := by
  apply Units.ext
  change (a * (Mot.rep F d).val * a⁻¹).val.map σ = _
  unfold Base.directed
  rw [Arch.lift_embed_symm, p.rep_left d ea, p.rep_left _ ea, p.twist_left]
  exact Matrix.ext fun i j => (Arch.restrict_val σ _).symm

/-- Recovery of the twisted operator up to conjugation inside the same group. -/
theorem Base.recover (p : F.Base) (d : F.Mot) {μ : (Matrix F.ι F.ι ℂ)ˣ}
    (h : ∃ y ∈ F.X.group, μ = y * (Mot.rep F d).val * y⁻¹) (σ : GalC) :
    ∃ z ∈ F.X.group, OAI.NumberTheory.Transcendence.Groups.twist σ μ =
      z * (Mot.rep F (p.directed (embed ((Arch.restrict σ)⁻¹)) d)).val * z⁻¹ := by
  obtain ⟨a, ha, ea⟩ := F.orbit.lift p.val p.property.2 p.property.1
  obtain ⟨y, hy, rfl⟩ := h
  let t := y * a⁻¹
  have ht : t ∈ F.X.group := F.X.group.mul_mem hy (F.X.group.inv_mem ha)
  have hm : OAI.NumberTheory.Transcendence.Groups.twist σ t ∈ F.X.group := F.X.definedOver_group σ (.rat _) ht
  refine ⟨OAI.NumberTheory.Transcendence.Groups.twist σ t * a, F.X.group.mul_mem hm ha, ?_⟩
  have hyt : y * (Mot.rep F d).val * y⁻¹ =
      t * (a * (Mot.rep F d).val * a⁻¹) * t⁻¹ := by unfold t; group
  rw [hyt, twist_mul, twist_mul, p.twist_rep d ea, twist_inv]
  group

#print axioms Base.local_dir
#print axioms Base.recover

end NumericalBridge.Frame
