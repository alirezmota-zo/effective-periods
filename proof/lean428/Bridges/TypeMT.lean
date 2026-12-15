import CMGeometry
import ArchRestrict

/-! # A CM comparison criterion for Mumford–Tate systems -/
noncomputable section
namespace PeriodFactor.Numbers.CMGeometry
open Matrix Galois OrbitRead NumberField
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.Exponential
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
  {K : IntermediateField ℚ k} [NumberField K] {m : Places K → ℕ}
  {dir : Γ → I} {label : I → Γ}
  {X : HSys ι} {b : Module.Basis ι ℚ K} {hm : CM.Weight placeConj 1 m}

theorem mt_central {A : Matrix ι ι ℂ}
    (hr : IsRationalPoint ℚ A) (ht : ∀ t, A * (X.T t).val = (X.T t).val * A) :
    X.mt id ≤ central A := by
  apply (X.restrict ⊤ id).group_le (central_closed _) (central_rat hr) ht
  intro σ hσ
  have h : σ = RingEquiv.refl ℂ :=
    RingEquiv.ext fun z => hσ ⟨z,IntermediateField.mem_top⟩
  rw [h,RSys.jump,twist_refl,inv_mul_cancel]
  exact (central A).one_mem

/-- Rational Betti endomorphisms commuting with the Hodge torus descend
on the de Rham side if the comparison group lies in the Mumford–Tate group. -/
theorem dR_descent (hmt : X.group ≤ X.mt id) {A : Matrix ι ι ℂ}
    (hr : IsRationalPoint ℚ A) (ht : ∀ t, A * (X.T t).val = (X.T t).val * A) :
    IsRationalPoint qbar (X.dR X A) := by
  have hle := mt_central (X := X) hr ht
  intro σ hs
  have hc := hle (hmt (X.jump_mem_group hs))
  let Q := twist σ X.P
  change A * ((X.P⁻¹).val * Q.val) = (X.P⁻¹).val * Q.val * A at hc
  have hA : A.map σ.toRingHom = A := hr σ (.rat _)
  change (X.P.val * A * (X.P⁻¹).val).map σ.toRingHom = _
  rw [Matrix.map_mul,Matrix.map_mul,hA]
  change Q.val * A * (Q⁻¹).val = X.P.val * A * (X.P⁻¹).val
  have h := congrArg (fun M => X.P.val * M * (Q⁻¹).val) hc
  simpa only [← mul_assoc, Units.mul_inv, one_mul, mul_assoc _ Q.val (Q⁻¹).val, mul_one]
    using h.symm

theorem descends_of_mt (hmt : X.dual.group ≤ X.dual.mt id)
    (rot : Rotation X b hm) : Descends X b := by
  intro r σ hσ
  let A : Matrix ι ι ℂ := (dualAction b r).map Rat.cast
  have hr : IsRationalPoint ℚ Aᵀ := by
    intro τ _
    change Aᵀ.map τ.toRingHom = Aᵀ
    ext i j
    simp [A]
  have e : X.dual.dR X.dual Aᵀ = (X.dR X A)ᵀ := by
    simp only [RSys.dR, RSys.dual_P, glDual_val, glDual_inv_val, transpose_mul,
      Matrix.mul_assoc]
  have h := dR_descent hmt hr (dual_comm rot r) σ hσ
  rw [e,twist_matrix_transpose] at h
  exact Matrix.transpose_injective h

/-- Direct use of an arbitrary real homological marking. -/
theorem rotation_of_pure {J₀ : Matrix ι ι ℝ} (hp : (asType hm).Pure J₀ b)
    (h : ∀ t : HT, (X.T t).val =
      (((t.1 : ℂ)⁻¹ + (t.2 : ℂ)⁻¹) / 2) • (1 : Matrix ι ι ℂ) +
      (((t.1 : ℂ)⁻¹ - (t.2 : ℂ)⁻¹) / (2 * Complex.I)) • J₀.map Complex.ofReal) :
    Rotation X b hm := by
  intro t
  have hJ : J b hm = J₀.map Complex.ofReal :=
    ((CMType.basis_pure_iff_spectral b _).mp
      (CMType.basis_pure_structureMatrix b (asType hm))).symm.trans
      ((CMType.basis_pure_iff_spectral b _).mp hp)
  rw [hJ,h]


/-- Diagonalisation uses just the definition of the Mumford–Tate group. -/
theorem mt_spectral (rot : Rotation X b hm) {u : GL ι ℂ}
    (hu : u ∈ X.dual.mt id) : u.valᵀ ∈ (CMType.spectral b).range := by
  apply (CMType.commute_iff_mem_range b _).mp
  intro r
  let A : Matrix ι ι ℂ := (dualAction b r).map Rat.cast
  have hr : IsRationalPoint ℚ Aᵀ := by
    intro τ _
    change Aᵀ.map τ.toRingHom = Aᵀ
    ext i j
    simp [A]
  have hc : Aᵀ * u.val = u.val * Aᵀ :=
    mt_central (X := X.dual) hr (dual_comm rot r) hu
  have h := congrArg Matrix.transpose hc
  rw [transpose_mul,transpose_mul,transpose_transpose] at h
  exact h.symm

theorem mt_abelian (rot : Rotation X b hm) {u v : GL ι ℂ}
    (hu : u ∈ X.dual.mt id) (hv : v ∈ X.dual.mt id) : u * v = v * u := by
  obtain ⟨d,hd⟩ := mt_spectral rot hu
  obtain ⟨e,he⟩ := mt_spectral rot hv
  apply Units.ext
  apply Matrix.transpose_injective
  rw [Units.val_mul,Units.val_mul,transpose_mul,transpose_mul,← hd,← he,← map_mul,← map_mul,
    mul_comm]

/-- The upstream homological data used here consist of a pure marking
and the rotation formula of AGp.Frame.Model.rotation. -/
def Models (Y : HSys ι) (p : CMType K) : Prop :=
  ∃ (b : Module.Basis ι ℚ K) (J₀ : Matrix ι ι ℝ), p.Pure J₀ b ∧
    ∀ t : HT, (Y.dual.T t).val =
      (((t.1 : ℂ)⁻¹ + (t.2 : ℂ)⁻¹) / 2) • (1 : Matrix ι ι ℂ) +
      (((t.1 : ℂ)⁻¹ - (t.2 : ℂ)⁻¹) / (2 * Complex.I)) • J₀.map Complex.ofReal

variable {A : Blocks I}

/-- A purely geometric coverage condition on Hodge systems. -/
def MTCover (A : Blocks I) (Y : ∀ j : A.J, HSys (A.R j).ι) : Prop :=
  ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ p : CMType K, ∃ j, Models (Y j) p

/-- A single comparison lemma using the generic comparison with Arch.action.
It needs neither a rationality hypothesis on de Rham endomorphisms nor a
choice of lifts to the complex numbers. -/
theorem comparisons_mt (Y : ∀ j : A.J, HSys (A.R j).ι)
    (mt : ∀ j, (A.R j).G ≤ (Y j).mt id)
    (same : ∀ j i, ∃ y ∈ (A.R j).G, (A.R j).g i = y * (A.R j).g (dir (label i)) * y⁻¹)
    (recover : ∀ j σ, ∃ y ∈ (A.R j).G,
      Arch.action (Y j) σ = y * (A.R j).g (dir (embed ((Arch.restrict σ)⁻¹))) * y⁻¹)
    (C : MTCover A Y) : CMComparisons A label := by
  intro K _ _ m hm
  obtain ⟨j,b,J₀,hp,hrot⟩ := C K (asType hm)
  have rot : Rotation (Y j).dual b hm := rotation_of_pure hp hrot
  have nz : (b : (A.R j).ι → K) ≠ 0 := by
    intro h
    let x := (restrict K inclusion).toRingHom
    apply comp_basis_ne_zero b x
    rw [h]
    funext i
    exact map_zero x
  refine ⟨j,b,J b hm,((Y j).T Arch.param).val,nz,pure b hm,dual rot,fun i => ?_⟩
  have clean (r : I) (u : GL (A.R j).ι ℂ)
      (h : ∃ y ∈ (A.R j).G, u = y * (A.R j).g r * y⁻¹) : u = (A.R j).g r := by
    obtain ⟨y,hy,rfl⟩ := h
    rw [mt_abelian rot (mt j hy) (mt j ((A.R j).mem r)),mul_inv_cancel_right]
  rw [clean _ _ (same j i)]
  obtain ⟨σ,hσ⟩ := Arch.restrict_surj (liftΓ (label i))⁻¹
  have e := clean _ _ (recover j σ)
  rw [hσ,inv_inv,embed_lift] at e
  rw [← e]
  apply twist_eq rot σ (label i)
  intro z
  have t := Arch.restrict_val σ (liftΓ (label i) z)
  rw [hσ] at t
  change (algebraMap k ℂ ((liftΓ (label i)).symm (liftΓ (label i) z))) =
    σ (label i z) at t
  rw [AlgEquiv.symm_apply_apply] at t
  exact t.symm

end PeriodFactor.Numbers.CMGeometry
#print axioms PeriodFactor.Numbers.CMGeometry.dR_descent
#print axioms PeriodFactor.Numbers.CMGeometry.descends_of_mt
#print axioms PeriodFactor.Numbers.CMGeometry.mt_abelian
#print axioms PeriodFactor.Numbers.CMGeometry.comparisons_mt

