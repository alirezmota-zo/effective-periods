import PeriodFactor.OrbitCone

/-!
# A bound unchanged when auxiliary blocks are added

The matrix orbit is needed only on the enlarged frame. The element to
be factored keeps its original expression on the original block.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

structure WeightFrame (k K : Type*) [Field k] [Field K] [Algebra k K] where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  B : Matrix ix ix K
  G : Subgroup (Matrix ix ix K)ˣ
  W : Matrix ix ix (Polynomial K)
  orbit : MatrixOrbit k B G
  total : TotalWeight G W

attribute [instance] WeightFrame.fin WeightFrame.dec
namespace WeightFrame

def stage (F : WeightFrame k K) : Subalgebra k K :=
  Algebra.adjoin k (Set.range (flat F.B))

def curve (F : WeightFrame k K) (g : F.G) : F.ix × F.ix → Polynomial K :=
  flat (pathMatrix (g.val : Matrix F.ix F.ix K) F.W F.B)

def DegreeLE (F : WeightFrame k K) (p : MvPolynomial (F.ix × F.ix) k) (d : ℕ) : Prop :=
  ∀ g : F.G, (aeval (F.curve g) p).natDegree ≤ d

theorem coordinate_bound (F : WeightFrame k K) (i : F.ix × F.ix) :
    ∃ d : ℕ, F.DegreeLE (X i) d := by
  let M := F.W * F.B.map Polynomial.C
  let d := Finset.univ.sup fun j => (M j i.2).natDegree
  refine ⟨d,fun g => ?_⟩
  rw [aeval_X,curve,flat,pathMatrix,Matrix.mul_assoc,Matrix.mul_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_le _ (M j i.2)).trans
    (Finset.le_sup (f := fun l => (M l i.2).natDegree) hj)

theorem bounded (F : WeightFrame k K) (p : MvPolynomial (F.ix × F.ix) k) :
    ∃ d, F.DegreeLE p d := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun g => ?_⟩
    rw [aeval_C]
    exact le_of_eq (Polynomial.natDegree_C (algebraMap k K c))
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e,fun g => ?_⟩
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (hd g) (he g))
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := F.coordinate_bound i
    refine ⟨d+e,fun g => ?_⟩
    rw [map_mul]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hd g) (he g))

def Extends (F U : WeightFrame k K) : Prop :=
  ∃ e : F.ix × F.ix → U.ix × U.ix,
    flat U.B ∘ e = flat F.B ∧ ∀ g : U.G, ∃ h : F.G, U.curve g ∘ e = F.curve h

theorem Extends.refl (F : WeightFrame k K) : F.Extends F :=
  ⟨id,rfl,fun g => ⟨g,rfl⟩⟩

theorem Extends.trans {F U V : WeightFrame k K} (h : F.Extends U) (h' : U.Extends V) :
    F.Extends V := by
  obtain ⟨i,r,hr⟩ := h
  obtain ⟨j,s,hs⟩ := h'
  refine ⟨j ∘ i,by rw [← Function.comp_assoc,s,r],fun g => ?_⟩
  obtain ⟨x,hx⟩ := hs g
  obtain ⟨y,hy⟩ := hr x
  exact ⟨y,by rw [← Function.comp_assoc,hx,hy]⟩

theorem Extends.stage_le {F U : WeightFrame k K} (h : F.Extends U) : F.stage ≤ U.stage := by
  obtain ⟨i,r,_⟩ := h
  apply Algebra.adjoin_mono
  rw [← r]
  exact Set.range_comp_subset_range _ _

end WeightFrame
end PeriodFactor.FiniteMotion
