import GeometricRows
import ListCells

/-! # Enumerating comparison tasks without postulating a tower -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers Frame FrameTower OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.Exponential
open NumberField
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
variable {p : RSys.Pred qbar HT}

namespace Geometry
variable (H : Geometry p)
def toCell {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} {B : Matrix ι ι ℂ}
    (D : Graded p w B) : Cell where
  ι := ι
  X := D.X
  stage := D.stage H.tensor H.comparison

def requests (t : Test) := (H.join t).some

structure Schedule (H : Geometry p) where
  B : ℕ → Cell
  list : ListCells p B
  two : H.toCell H.two ∈ Set.range B
  linked : H.toCell H.linked ∈ Set.range B
  rows : ∀ t : Test, H.toCell (H.requests t).frame ∈ Set.range B

theorem enumerate : Nonempty (Schedule H) := by
  classical
  letI : Countable P := count_periods
  let Good := {c : Cell // p c.X}
  have cm (K : IntermediateField ℚ k) [NumberField K] [IsCMField K] (m : CMType K) :
      ∃ c : Good, CMGeometry.Models c.val.X m := by
    obtain ⟨c,hc,he⟩ := H.cm K m
    exact ⟨⟨c,hc⟩,he⟩
  obtain ⟨S,hs,hS⟩ := count_cm (α := Good)
    (fun _ _ _ m c => CMGeometry.Models c.val.X m) cm
  have pe (x : P) : ∃ c : Good, ∃ u v : c.val.ι, c.val.sys.B u v = P.val x := by
    obtain ⟨c,hc,he⟩ := H.single x
    exact ⟨⟨c,hc⟩,he⟩
  choose f hf using pe
  let g (t : Test) : Good := ⟨H.toCell (H.requests t).frame,(H.requests t).frame.mem⟩
  let l : Good := ⟨H.toCell H.two,H.two.mem⟩
  let z : Good := ⟨H.toCell H.linked,H.linked.mem⟩
  let U := insert l (insert z (Set.range g ∪ Set.range f ∪ S))
  have hu : U.Countable :=
    (((Set.countable_range g).union (Set.countable_range f)).union hs).insert z |>.insert l
  obtain ⟨r,hr⟩ := hu.exists_eq_range ⟨l,Set.mem_insert _ _⟩
  let B (n : ℕ) := (r n).val
  have he {x : Good} (h : x ∈ U) : x.val ∈ Set.range B := by
    rw [hr] at h
    obtain ⟨n,rfl⟩ := h
    exact ⟨n,rfl⟩
  have mem (n : ℕ) : p (B n).X := (r n).property
  refine ⟨⟨B,⟨H.tensor,H.comparison,mem,?_,?_,?_⟩,he (x := l) (by simp [U]),
    he (x := z) (by simp [U]),fun t => he (x := g t) (by simp [U])⟩⟩
  · intro n i j
    exact H.reverse _ (mem n) (B n).stage.F_zero (i,j)
  · intro x
    obtain ⟨n,hn⟩ := he (x := f x) (by simp [U])
    refine ⟨n,?_⟩
    rw [hn]
    exact hf x
  intro K _ _ m
  obtain ⟨c,hc,h⟩ := hS K m
  obtain ⟨n,hn⟩ := he (x := c) (by simp [U,hc])
  refine ⟨n,?_⟩
  rw [hn]
  exact h

end Geometry
end NumericalBridge
#print axioms NumericalBridge.Geometry.enumerate
