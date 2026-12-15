import BlockProjection
import Mathlib.Topology.Instances.Matrix

/-!
# Specialization along a continuous path of invertible matrices

A Zariski closed subgroup of the complex general linear group contains the
special value at zero of a path whose matrices and inverses vary continuously
and belong to the subgroup off zero. Both coordinates of a unit are used.
-/
noncomputable section
namespace NumericalBridge.Projectors
open OAI.NumberTheory.Transcendence.Groups Matrix ReflectionPoint
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

private def test {X : Type} (f : ℂ → X) : Subalgebra ℂ (X → ℂ) where
  carrier := {g | Continuous (fun z => g (f z))}
  add_mem' {_ _} hx hy := Continuous.add hx hy
  mul_mem' {_ _} hx hy := Continuous.mul hx hy
  algebraMap_mem' _ := continuous_const
  zero_mem' := continuous_const
  one_mem' := continuous_const

private theorem test_pi {X I : Type} [Preaffine X] (f : ℂ → I → X)
    (hf : ∀ i, coords X ≤ test (fun z => f z i)) : coords (I → X) ≤ test f := by
  change (⨆ i : I, (coords X).map (functionPull (fun x : I → X => x i))) ≤ _
  apply iSup_le
  rintro i _ ⟨g, hg, rfl⟩
  exact hf i hg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem test_matrix (f : ℂ → Matrix ι ι ℂ) (hf : Continuous f) :
    coords (Matrix ι ι ℂ) ≤ test f := by
  apply test_pi (fun z i j => f z i j)
  intro i
  apply test_pi
  intro j
  apply Algebra.adjoin_le
  rintro _ rfl
  exact hf.matrix_elem i j

private theorem test_units (f : ℂ → GL ι ℂ)
    (hf : Continuous (fun z => (f z).val)) (hi : Continuous (fun z => ((f z)⁻¹).val)) :
    coords (GL ι ℂ) ≤ test f := by
  let p := fun z => ((f z).val, ((f z)⁻¹).val)
  let M := Matrix ι ι ℂ
  have hp : coords (M × M) ≤ test p := by
    change (coords M).map (functionPull Prod.fst) ⊔ (coords M).map (functionPull Prod.snd) ≤ _
    apply sup_le
    · rintro _ ⟨g,hg,rfl⟩
      exact test_matrix _ hf hg
    · rintro _ ⟨g,hg,rfl⟩
      exact test_matrix _ hi hg
  rintro _ ⟨g,hg,rfl⟩
  exact hp hg

theorem specialize_zero {G : Subgroup (GL ι ℂ)} (hg : ZClosed (SetLike.coe G))
    (f : ℂ → GL ι ℂ) (hf : Continuous (fun z => (f z).val))
    (hi : Continuous (fun z => ((f z)⁻¹).val)) (hm : ∀ z : ℂ, z ≠ 0 → f z ∈ G) :
    f 0 ∈ G := by
  have hc : @Continuous ℂ (GL ι ℂ) _ (zariski _) f := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨g,rfl⟩
    have h : Continuous (fun z => g.val (f z)) := test_units f hf hi g.property
    exact isOpen_ne_fun h continuous_const
  have hs : IsClosed (f ⁻¹' SetLike.coe G) := by
    letI := zariski (GL ι ℂ)
    exact IsClosed.preimage hc hg
  exact closure_minimal (s := ({(0:ℂ)}ᶜ : Set ℂ)) (t := f ⁻¹' SetLike.coe G)
    (fun z hz => hm z hz) hs ((dense_compl_singleton (0:ℂ)) 0)

/-- The two continuous matrix coordinates combine to an invertible path. -/
def unitCurve (f g : ℂ → Matrix ι ι ℂ) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z : ℂ, z ≠ 0 → f z * g z = 1)
    (hgf : ∀ z : ℂ, z ≠ 0 → g z * f z = 1) (z : ℂ) : GL ι ℂ := by
  have e : (fun z => f z * g z) = fun _ => 1 :=
    Continuous.ext_on (dense_compl_singleton (0:ℂ)) (hf.mul hg) continuous_const
      (fun z hz => hfg z hz)
  have e' : (fun z => g z * f z) = fun _ => 1 :=
    Continuous.ext_on (dense_compl_singleton (0:ℂ)) (hg.mul hf) continuous_const
      (fun z hz => hgf z hz)
  exact ⟨f z, g z, congrFun e z, congrFun e' z⟩

theorem right_zero {F : Frame}
    (f g : ℂ → Matrix F.ι F.ι ℂ) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z : ℂ, z ≠ 0 → f z * g z = 1)
    (hgf : ∀ z : ℂ, z ≠ 0 → g z * f z = 1)
    (hm : ∀ z : ℂ, z ≠ 0 → Right F.B F.X.group (f z)) :
    Right F.B F.X.group (f 0) := by
  let c := unitCurve f g hf hg hfg hgf
  let b := F.X.P⁻¹
  let v := fun z => b * c z * b⁻¹
  have h : Continuous (fun z => (v z).val) :=
    (continuous_const.mul hf).mul continuous_const
  have h' : Continuous (fun z => ((v z)⁻¹).val) := by
    simp only [v, _root_.mul_inv_rev, inv_inv, Units.val_mul]
    exact continuous_const.mul (hg.mul continuous_const)
  have ev (z : ℂ) : (v z).val * F.B = F.B * f z := by
    change (b * c z * b⁻¹ * b).val = (b * c z).val
    rw [inv_mul_cancel_right]
  refine ⟨v 0, specialize_zero F.X.zClosed_group v h h' ?_, ev 0⟩
  intro z hz
  obtain ⟨a, ha, ea⟩ := hm z hz
  have he : v z = a := Units.ext (F.orbit.unit.mul_left_inj.mp ((ev z).trans ea.symm))
  rwa [he]

#print axioms right_zero
end NumericalBridge.Projectors
