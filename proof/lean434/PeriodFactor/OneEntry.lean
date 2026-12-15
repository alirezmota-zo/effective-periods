import PeriodFactor.MixedRows

/-! # A single non-redundant mixed entry already gives a prime element -/
noncomputable section
namespace PeriodFactor.Numbers.Window
open Moving
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {σ : Type} {A : Atlas} {y : σ → P} {j : σ} {S : Subalgebra k ℂ}

theorem separate (S : Submodule k ℂ) {x : ℂ} (hx : x ∉ S) :
    ∃ l : Dual, S ≤ LinearMap.ker l ∧ l x = 1 := by
  obtain ⟨e,hne,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(e x)⁻¹ • e,?_,?_⟩
  · intro z hz
    have hm := Submodule.mem_map_of_mem (f := e) hz
    rw [he] at hm
    change (e x)⁻¹ • e z = (0:k)
    rw [show e z = 0 from hm,smul_zero]
  · exact inv_mul_cancel₀ hne

/-- No hypotheses about the other slots or CM types occur here. -/
theorem Slot.pencil (B : Slot A y S j) (h : (y j : ℂ) ∉ S) :
    Nonempty (Pencil (fun _ : Unit => y j) tau) := by
  let E := B.entry
  have hx : E.factor • (y j : ℂ) ∉ S.toSubmodule := by
    intro he
    have hm := S.toSubmodule.smul_mem E.factor⁻¹ he
    rw [inv_smul_smul₀ E.factor_ne] at hm
    exact h hm
  obtain ⟨l,hl,hx⟩ := separate S.toSubmodule hx
  have h1 : l 1 = 0 := hl S.one_mem
  have hy : A.cover.D l (y j) = 1 := by rw [E.leading l hl,hx,map_one]
  obtain ⟨r,hr⟩ := A.cover.strict
  let T : Triangular k (fun _ : Unit => y j) tau := {
    w := fun _ => 0
    rank := r
    d := fun _ => A.cover.D l
    S := fun _ => Finset.univ
    finite := fun i _ hi => (hi (Finset.mem_univ i)).elim
    add := fun _ a b => (A.cover.laws l h1 a b).1
    mul := fun _ a b => (A.cover.laws l h1 a b).2
    drop := fun _ => hr l h1
    tate := fun _ => A.cover.fixed l h1
    diag := fun _ => hy
    lower := fun i j hne _ => (hne (Subsingleton.elim i j)).elim
    stable := fun _ _ => hy.symm ▸ one_mem _ }
  exact T.pencil

theorem Slot.prime (B : Slot A y S j) (h : (y j : ℂ) ∉ S) : Prime (y j) := by
  obtain ⟨p⟩ := B.pencil h
  exact p.transport.prime_coord ()

theorem Slot.alternative (B : Slot A y S j) : (y j : ℂ) ∈ S ∨ Prime (y j) :=
  or_iff_not_imp_left.mpr B.prime

end PeriodFactor.Numbers.Window
