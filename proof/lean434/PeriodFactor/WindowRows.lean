import PeriodFactor.WindowSpan

/-!
# Reading effective rows of a comparison matrix

Only a single row of the numerical matrix and a single column of the
conjugated infinitesimal weight operator enter the formula for a generator.
-/
noncomputable section
namespace PeriodFactor.Numbers.Window
open FiniteMotion RightDescent MvPolynomial
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

structure Line where
  ix : Type
  [fin : Fintype ix]
  b : ix → P
  z : ix → ℂ

attribute [instance] Line.fin
namespace Line
variable (R : Line)

open scoped Classical in
def row : Row := Finset.univ.toList.map (fun i => (R.b i, R.z i))

theorem read_eq (l : Dual) :
    (read l R.row : ℂ) = ∑ u, (R.b u : ℂ) * algebraMap k ℂ (l (R.z u)) := by
  classical
  rw [read,row,List.map_map,Finset.sum_map_toList]
  change P.val (∑ u, l (R.z u) • R.b u) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [map_smul,Algebra.smul_def,mul_comm]
    rfl

theorem mem {p : P × ℂ} (hp : p ∈ R.row) : ∃ i, (R.b i,R.z i) = p := by
  obtain ⟨i,_,e⟩ := List.mem_map.mp hp
  exact ⟨i,e⟩

/-- Identify the relevant row and column on any joint enlargement. -/
structure InBlock (F : Block) (x : P) where
  i : F.ix
  j : F.ix
  e : R.ix ↪ F.ix
  entry : F.B i j = (x : ℂ)
  same : ∀ u, F.B i (e u) = (R.b u : ℂ)
  col : ∀ u, (F.B⁻¹ * F.Z * F.B) (e u) j = R.z u
  outside : ∀ v, v ∉ Set.range e → (F.B⁻¹ * F.Z * F.B) v j = 0

theorem fits {F : Block} {x : P} (h : R.InBlock F x) (l : Dual) :
    F.Fits l x R.row := by
  classical
  refine ⟨X (h.i,h.j),by rw [Block.value,aeval_X]; exact h.entry,?_⟩
  rw [Block.variation,directional_X,R.read_eq]
  change (F.V l) h.i h.j = _
  rw [Block.V,Matrix.mul_apply]
  symm
  let f (v : F.ix) := F.B h.i v * ((F.B⁻¹ * F.Z * F.B).map ((algebraMap k ℂ) ∘ l)) v h.j
  trans ∑ v ∈ Finset.univ.map h.e, f v
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [f,Matrix.map_apply,Function.comp_apply]
    rw [h.same,h.col]
  · refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro v _ hv
    have hv' : v ∉ Set.range h.e := by
      rintro ⟨u,rfl⟩
      exact hv (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩)
    dsimp only [f,Matrix.map_apply,Function.comp_apply]
    rw [h.outside v hv',map_zero,map_zero,mul_zero]

end Line
