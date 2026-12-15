import PeriodFactor.Cover
import PeriodFactor.ScaleDescent
import PeriodFactor.ScaleBasis
import PeriodFactor.ScaleOrbit

/-!
# Descent of a scaling matrix with arbitrary field coefficients

A complex change of basis cannot simply be applied to numerical periods.
The entries of the change, its inverse and the motion generate a finite
type coefficient algebra. Specialize that algebra, preserving the motion
on every algebraic point of the locus. Density then transfers the motion
to the original tuple.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype ι] [DecidableEq ι]

def Doubles (k : Type*) [Field k] {K ι : Type*} [Field K] [Algebra k K]
    [Fintype ι] [DecidableEq ι] (b : ι → K) (i : ι) : Prop :=
  ∃ (M L R : Matrix ι ι K) (w : ι → ℕ),
    L*R = 1 ∧ (∀ a j, (M*L) a j = L a j * (2:K)^(w j)) ∧
    (∀ a, L a i = if a = i then 1 else 0) ∧ w i = 1 ∧
    ∀ q : ι → k, Point b q → ∀ p : MvPolynomial ι k, aeval b p = 0 →
      aeval (moveOver (fun j => algebraMap k K (q j)) M) p = 0

variable [IsAlgClosed k]

theorem Doubles.descend {b : ι → K} {i : ι} (h : Doubles k b i) :
    ∃ (L : Matrix ι ι k) (w : ι → ℕ),
      Algebra.adjoin k (Set.range (move b L)) = Algebra.adjoin k (Set.range b) ∧
      move b L i = b i ∧ w i = 1 ∧
      ∀ p : MvPolynomial ι k, aeval (move b L) p = 0 →
        aeval (fun j => move b L j * (2 : K) ^ (w j)) p = 0 := by
  obtain ⟨M,L,R,w,hl,he,hi,hw,hm⟩ := h
  let W := Algebra.adjoin k (Set.range (flat M) ∪ Set.range (flat L) ∪ Set.range (flat R))
  letI : Algebra.FiniteType k W :=
    Algebra.FiniteType.adjoin_of_finite (((Set.finite_range _).union
      (Set.finite_range _)).union (Set.finite_range _))
  obtain ⟨φ⟩ := finite_point k W
  let N : Matrix ι ι W := Matrix.of fun a j => ⟨M a j,
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨(a,j),rfl⟩))⟩
  let U : Matrix ι ι W := Matrix.of fun a j => ⟨L a j,
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(a,j),rfl⟩))⟩
  let V : Matrix ι ι W := Matrix.of fun a j => ⟨R a j,
    Algebra.subset_adjoin (Or.inr ⟨(a,j),rfl⟩)⟩
  have eN : N.map W.val = M := rfl
  have eU : U.map W.val = L := rfl
  have eV : V.map W.val = R := rfl
  have inv : U*V = 1 := by
    apply Matrix.map_injective (show Function.Injective W.val from fun _ _ e => Subtype.ext e)
    change (U*V).map W.val = Matrix.map 1 W.val
    rw [Matrix.map_mul,eU,eV,hl,Matrix.map_one _ (map_zero _) (map_one _)]
  have wt (a j : ι) : (N*U) a j = U a j * (2:W) ^ (w j) := by
    apply (show Function.Injective W.val from fun _ _ e => Subtype.ext e)
    change ((N*U).map W.val) a j = W.val _
    rw [Matrix.map_mul,eN,eU,he,map_mul,map_pow,map_ofNat]
    rfl
  have col (a : ι) : U a i = if a = i then 1 else 0 := by
    apply (show Function.Injective W.val from fun _ _ e => Subtype.ext e)
    change L a i = W.val _
    rw [hi,apply_ite W.val,map_one,map_zero]
  have pr : Preserves b (N.map φ) := by
    apply preserve_specialize N _ φ
    intro q hq p hp
    rw [aeval_map_algebraMap]
    apply (show Function.Injective W.val from fun _ _ e => Subtype.ext e)
    rw [comp_aeval_apply,map_zero]
    simp only [moveOver,Algebra.algebraMap_self_apply,map_sum,map_mul,AlgHom.commutes]
    exact hm q hq p hp
  have e1 : U.map φ * V.map φ = 1 := by
    rw [← Matrix.map_mul,inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have e2 (a j : ι) : (N.map φ * U.map φ) a j = U.map φ a j * (2:k) ^ (w j) := by
    rw [← Matrix.map_mul,Matrix.map_apply,wt,map_mul,map_pow,map_ofNat]
    rfl
  have e3 (a : ι) : U.map φ a i = if a = i then 1 else 0 := by
    rw [Matrix.map_apply,col,apply_ite φ,map_one,map_zero]
  obtain ⟨ha,hb,hc⟩ := scale_basis b _ _ _ w i pr e1 e2 e3
  exact ⟨U.map φ,w,ha,hb,hw,hc⟩

def WeightedCover (A : Subalgebra k K) (τ : A) : Prop :=
  ∀ s : Finset A, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : ι → K) (i : ι),
    (∀ j, b j ∈ A) ∧ (∀ a ∈ s, (a : K) ∈ Algebra.adjoin k (Set.range b)) ∧
    b i = (τ : K) ∧ Doubles k b i

theorem WeightedCover.scales {A : Subalgebra k K} {τ : A} (H : WeightedCover A τ) :
    Scales k τ := by
  intro s
  obtain ⟨ι,fi,di,b,i,hb,hs,hτ,h⟩ := H s
  obtain ⟨L,w,ha,he,hw,hp⟩ := h.descend
  have mem := move_mem hb L
  let u := liftTuple A (move b L) mem
  refine ⟨ι,fi,u,w,i,fun z hz => lift_mem mem (by rw [ha]; exact hs z hz),
    Subtype.ext (he.trans hτ),hw,?_⟩
  intro p h0
  have h' := hp p (by rw [← lift_aeval mem]; exact (congrArg A.val h0).trans (map_zero _))
  apply (show Function.Injective A.val from fun _ _ e => Subtype.ext e)
  rw [comp_aeval_apply,map_zero]
  simp only [map_mul,map_pow,map_ofNat]
  exact h'

end PeriodFactor.FiniteMotion

