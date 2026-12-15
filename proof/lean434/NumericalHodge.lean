import HodgeProjectors
import ArithmeticTower

/-! # Constructing the compatible right cocharacters from archimedean stages -/
noncomputable section
namespace NumericalBridge
open Matrix PeriodFactor.Numbers Frame FrameTower Projectors
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 260000

structure Cell where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  X : RSys qbar HT ι
  stage : Arch.Stage X
attribute [instance] Cell.fin Cell.dec

namespace Cell
variable (c : Cell)
abbrev sys : Frame := { ι := c.ι, ops := HT, X := c.X, gen := c.stage.generic }
def support := (hodge_split c.X c.stage).choose
def split : Split c.ι c.support := (hodge_split c.X c.stage).choose_spec.choose
theorem stable (σ : ℂ ≃ₐ[k] ℂ) : c.split.Preserves (c.split.map σ) :=
  (hodge_split c.X c.stage).choose_spec.choose_spec.1 σ

theorem compare (t : ℂˣ) : (c.X.T (t,1)).val * c.sys.B = c.sys.B * c.split.mu (t:ℂ) :=
  (hodge_split c.X c.stage).choose_spec.choose_spec.2 t

theorem right (t : ℂ) (ht : t ≠ 0) :
    ReflectionPoint.Right c.sys.B c.sys.X.group (c.split.mu t) := by
  let z := Units.mk0 t ht
  refine ⟨c.X.T (z,1), ?_,c.compare z⟩
  change c.X.T (z,1) ∈ c.X.group
  rw [c.stage.group_eq]
  exact c.X.T_mem_mt id (z,1)

theorem cancel {ι κ : Type} [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℂ}
    (u : IsUnit D) {U W : Matrix ι κ ℂ} (h : D * U = D * W) : U = W := by
  have he := congrArg (fun Y => D⁻¹ * Y) h
  simpa only [D.nonsing_inv_mul_cancel_left _ (D.isUnit_iff_isUnit_det.mp u)] using he

theorem follow {e : Cell} {E : Matrix c.ι e.ι ℂ}
    (h : c.sys.B * E = E * e.sys.B)
    (g : ∀ t : ℂˣ, (c.X.T (t,1)).val * E = E * (e.X.T (t,1)).val) :
    Along E c.split e.split := by
  intro t ht
  let z := Units.mk0 t ht
  apply cancel c.sys.orbit.unit
  change c.sys.B * (c.split.mu (z:ℂ) * E) = c.sys.B * (E * e.split.mu (z:ℂ))
  rw [← Matrix.mul_assoc,← c.compare z, Matrix.mul_assoc,h,← Matrix.mul_assoc,g z,
    Matrix.mul_assoc, e.compare z, ← Matrix.mul_assoc c.sys.B, h, Matrix.mul_assoc]

theorem pin {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    {E : Matrix c.ι ι ℂ} (g : ∀ t : ℂˣ,
      (c.X.T (t,1)).val * (c.sys.B * E) =
        (c.sys.B * E) * diagonal fun j => (t:ℂ)^w j) :
    Along E c.split (grid w) := by
  intro t ht
  let z := Units.mk0 t ht
  apply cancel c.sys.orbit.unit
  change c.sys.B * (c.split.mu (z:ℂ) * E) = c.sys.B * (E * (grid w).mu (z:ℂ))
  rw [← Matrix.mul_assoc,← c.compare z,Matrix.mul_assoc,g z,grid_mu,Matrix.mul_assoc]

end Cell

abbrev data (L : ℕ → Cell) : Projectors.Data (fun j => (L j).sys) (fun j => (L j).support) :=
  ⟨fun j => (L j).split,fun j => (L j).stable,fun j => (L j).right⟩

def chart (L : ℕ → Cell) (n : ℕ) : Chart (data L) n where
  X := (L n).X
  comparison := rfl
  stage := (L n).stage
  hodge := (L n).compare Arch.two

end NumericalBridge
#print axioms NumericalBridge.Cell.follow
#print axioms NumericalBridge.data
