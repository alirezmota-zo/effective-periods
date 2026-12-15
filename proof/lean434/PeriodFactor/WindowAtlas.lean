import PeriodFactor.WindowRows
import PeriodFactor.ProjectVelocity

/-! # Finite matrix comparisons on a spanning set of numerical entries -/
noncomputable section
namespace PeriodFactor.Numbers.Window
open FiniteMotion RightDescent
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

/-- A polynomial path inside a comparison group, based at the identity. -/
structure Path where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  B : Matrix ix ix ℂ
  G : Subgroup (Matrix ix ix ℂ)ˣ
  orbit : MatrixOrbit k B G
  W : Matrix ix ix (Polynomial ℂ)
  one : matAt W 1 = 1
  moves : ∀ t : ℂ, t ≠ 0 → ∃ g ∈ G, (g : Matrix ix ix ℂ) = matAt W t

attribute [instance] Path.fin Path.dec

def Path.block (F : Path) (π : ℂ →ₗ[k] ℂ) : Block where
  ix := F.ix
  B := F.B
  Z := (velocity F.W).map π
  valid := projected_curve_descend F.orbit F.one F.moves π

theorem exists_projection :
    ∃ π : ℂ →ₗ[k] ℂ, (∀ x : k, π x = (x : ℂ)) ∧ ∀ z, ∃ x : k, π z = (x : ℂ) := by
  let i := Algebra.linearMap k ℂ
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k ℂ).injective)
  refine ⟨i.comp p,fun x => ?_,fun z => ⟨p z,rfl⟩⟩
  exact congrArg i (LinearMap.congr_fun hp x)

structure Atlas where
  J : Type
  x : J ↪ P
  w : J → ℕ
  span : Submodule.span k (Set.range x) = ⊤
  R : J → Line
  low : ∀ j u, (∃ i, w i < w j ∧ x i = (R j).b u) ∨
    ∃ c : k, (R j).z u = (c : ℂ)
  t : J
  tate : x t = tau
  fixed : ∀ u, ∃ c : k, (R t).z u = (c : ℂ)
  π : ℂ →ₗ[k] ℂ
  joint : ∀ s : Finset J, ∃ F : Path, ∀ j ∈ s, Nonempty ((R j).InBlock (F.block π) (x j))

namespace Atlas
variable (A : Atlas)

def family : Family where
  J := A.J
  x := A.x
  r j := (A.R j).row
  w := A.w
  span := A.span
  lower := by
    intro j p hp
    obtain ⟨u,rfl⟩ := (A.R j).mem hp
    rcases A.low j u with ⟨i,h,e⟩ | h
    · exact Or.inl (Submodule.subset_span ⟨i,h,e⟩)
    exact Or.inr h
  t := A.t
  tate := A.tate
  fixed := by
    intro p hp
    obtain ⟨u,rfl⟩ := (A.R A.t).mem hp
    exact A.fixed u
  joint := by
    intro s l _
    obtain ⟨F,hF⟩ := A.joint s
    refine ⟨F.block A.π,fun j hj => ?_⟩
    obtain ⟨h⟩ := hF j hj
    exact (A.R j).fits h l

def cover := A.family.cover

theorem read_generator (l : Dual) (j : A.J) :
    (A.cover.D l (A.x j) : ℂ) =
      ∑ u, ((A.R j).b u : ℂ) * algebraMap k ℂ (l ((A.R j).z u)) :=
  (congrArg P.val (A.family.cover_entry l j)).trans ((A.R j).read_eq l)

end Atlas
end PeriodFactor.Numbers.Window
