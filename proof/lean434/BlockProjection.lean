import MoveAutomorphism
import RightSpecialization
import PeriodFactor.KPiece
import SystemBridge
import TowerPoints

/-! # Restriction and lifting of algebraic right symmetries -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion ReflectionPoint
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 260000

structure Frame where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  ops : Type
  X : RSys qbar ops ι
  gen : X.Generic

attribute [instance] Frame.fin Frame.dec

namespace Frame
variable (F : Frame)
def B := (F.X.P⁻¹).val

theorem orbit : MatrixOrbit k F.B F.X.group := system_orbit F.X F.gen

def Mot := {q : Matrix F.ι F.ι k // IsUnit q ∧ Right F.B F.X.group (q.map (algebraMap k ℂ))}

structure Includes (S L : Frame) (e : S.ι ↪ L.ι) : Prop where
  inside : ∀ i j, L.B (e i) (e j) = S.B i j
  outside : ∀ i ∉ Set.range e, ∀ j, L.B i (e j) = 0

theorem transform (σ : ℂ ≃ₐ[k] ℂ) :
    ∃ U : Matrix F.ι F.ι ℂ, IsUnit U ∧ Right F.B F.X.group U ∧ F.B.map σ = F.B * U := by
  obtain ⟨g,h⟩ := ((system_iff F.X).mp F.gen).change σ
  let u := F.X.P * g.val * F.X.P⁻¹
  have he : F.B * u.val = g.val.val * F.B := by
    change (F.X.P⁻¹ * (F.X.P * g.val * F.X.P⁻¹)).val = (g.val * F.X.P⁻¹).val
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  exact ⟨u.val, u.isUnit, ⟨g.val,g.property,he.symm⟩,h.symm.trans he.symm⟩

theorem extend_motion (m : F.Mot) :
    ∃ σ : ℂ ≃ₐ[k] ℂ, F.B.map σ = F.B * m.val.map (algebraMap k ℂ) := by
  apply right_automorphism m.property.1
  obtain ⟨g,hg,e⟩ := m.property.2
  rw [← e]
  exact F.orbit.generic g hg

variable {S L : Frame} {e : S.ι ↪ L.ι}

def column (e : S.ι ↪ L.ι) : Matrix L.ι S.ι ℂ :=
  Matrix.of fun i j => if i = e j then 1 else 0

theorem read_column (M : Matrix L.ι L.ι ℂ) (i : L.ι) (j : S.ι) :
    (M * column (S := S) (L := L) e) i j = M i (e j) := by
  simp [Matrix.mul_apply,column]
theorem read_inside (M : Matrix S.ι S.ι ℂ) (i j : S.ι) :
    (column (S := S) (L := L) e * M) (e i) j = M i j := by
  simp [Matrix.mul_apply,column,e.injective.eq_iff]
theorem read_outside (M : Matrix S.ι S.ι ℂ) (i : L.ι) (hi : i ∉ Set.range e) (j : S.ι) :
    (column (S := S) (L := L) e * M) i j = 0 := by
  have hn (t : S.ι) : i ≠ e t := fun he => hi ⟨t,he.symm⟩
  simp [Matrix.mul_apply,column,hn]

theorem Includes.comm (h : S.Includes L e) :
    L.B * column (S := S) (L := L) e = column (S := S) (L := L) e * S.B := by
  ext i j
  rw [read_column]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hi
    rw [read_inside,h.inside]
  rw [read_outside _ _ hi,h.outside i hi j]

theorem Includes.transport (h : S.Includes L e) (σ : ℂ ≃ₐ[k] ℂ)
    {U : Matrix L.ι L.ι ℂ} {V : Matrix S.ι S.ι ℂ}
    (hu : L.B.map σ = L.B * U) (hv : S.B.map σ = S.B * V) :
    (∀ i j, U (e i) (e j) = V i j) ∧ ∀ i ∉ Set.range e, ∀ j, U i (e j) = 0 := by
  let E := column (S := S) (L := L) e
  have hs : L.B.map σ * E = E * S.B.map σ := by
    ext i j
    rw [read_column, Matrix.map_apply]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hi
      rw [read_inside,Matrix.map_apply,h.inside]
    rw [read_outside _ _ hi,h.outside i hi j,map_zero]
  have hc : U * E = E * V := by
    have eq : L.B * E = E * S.B := h.comm
    have hj : L.B * (U * E) = L.B * (E * V) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,eq,← hu,hs, hv, Matrix.mul_assoc]
    have hg := congrArg (fun Z => L.X.P.val * Z) hj
    dsimp only [B] at hg
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using hg
  constructor
  · intro i j
    rw [← read_column (S := S) (L := L) (e := e) U, hc,read_inside]
  intro i hi j
  rw [← read_column (S := S) (L := L) (e := e) U,hc,read_outside _ _ hi]

theorem Includes.lift (h : S.Includes L e) (m : S.Mot) :
    ∃ q : L.Mot, (∀ i j, q.val (e i) (e j) = m.val i j) ∧
      ∀ i ∉ Set.range e, ∀ j, q.val i (e j) = 0 := by
  obtain ⟨σ,hσ⟩ := S.extend_motion m
  obtain ⟨U,u,hU,hu⟩ := L.transform σ
  obtain ⟨he,hz⟩ := h.transport σ hu hσ
  obtain ⟨Q,uQ,hQ,he',hz'⟩ := subblock_right L.orbit u hU e m.val he hz
  exact ⟨⟨Q,uQ,hQ⟩,he',hz'⟩

end Frame

structure FrameTower where
  sys : ℕ → Frame
  embed : ∀ {n m : ℕ}, n ≤ m → (sys n).ι ↪ (sys m).ι
  ok : ∀ {n m : ℕ} (h : n ≤ m), (sys n).Includes (sys m) (embed h)
  ident : ∀ n i, embed (le_refl n) i = i
  comp : ∀ {n m l : ℕ} (h : n ≤ m) (t : m ≤ l) i, embed (h.trans t) i = embed t (embed h i)

end NumericalBridge
