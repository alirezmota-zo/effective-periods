import PeriodFactor.HodgeWords
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite tests for the word orbit

Proportionality of common eigenvectors requires only propagation of linear
equations over ℂ. There are finite certificates of this propagation on any
spanning family. The full pair approximation condition also follows when
finite words with complex parameters reach the prescribed pairs.
-/

namespace PeriodFactor.Numbers.HodgeWords
noncomputable section
variable {I : Type} {H : I → HPath}

/-- Propagation of homogeneous linear equations in two entries. -/
def LinearOrbit (H : I → HPath) : Prop :=
  ∀ (a b : P) (x y : ℂ), (∀ l, x * (act H l a : ℂ) + y * (act H l b : ℂ) = 0) →
    x * genericPoint a + y * genericPoint b = 0

theorem PairOrbit.linear (h : PairOrbit H) : LinearOrbit H := by
  intro a b x y he
  have hc : IsClosed {z : ℂ × ℂ | x * z.1 + y * z.2 = 0} :=
    isClosed_eq ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)) continuous_const
  refine closure_minimal ?_ hc (h a b)
  rintro _ ⟨l,rfl⟩
  exact he l

theorem LinearOrbit.proportional (h : LinearOrbit H) {a b : P} {n : I → ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ea : Eigen H a n) (eb : Eigen H b n) :
    ∃ u : kˣ, a = algebraMap k P ↑u * b := by
  have e := h b a (a : ℂ) (-(b : ℂ)) fun l => by
    rw [neg_mul,← sub_eq_add_neg,sub_eq_zero,ea.act_eq,eb.act_eq]
    exact congrArg P.val (mul_left_comm a b _)
  rw [neg_mul,← sub_eq_add_neg,sub_eq_zero] at e
  obtain ⟨u,hu⟩ := (genericPoint_cross_iff a b hb).mp e
  have hn : u ≠ 0 := by
    intro hz
    exact ha (by rw [hu,hz,map_zero,zero_mul])
  exact ⟨Units.mk0 u hn,hu⟩

/-- Polynomial vanishing on the word orbit, with the generic pair as
target. Only the degree-one part is used below. -/
def ZariskiOrbit (H : I → HPath) : Prop :=
  ∀ (a b : P) (p : MvPolynomial Bool ℂ),
    (∀ l, MvPolynomial.eval (fun i => if i then (act H l a : ℂ) else (act H l b : ℂ)) p = 0) →
      MvPolynomial.eval (fun i => if i then genericPoint a else genericPoint b) p = 0

theorem ZariskiOrbit.linear (h : ZariskiOrbit H) : LinearOrbit H := by
  intro a b x y e
  let p : MvPolynomial Bool ℂ := MvPolynomial.C x * MvPolynomial.X true +
    MvPolynomial.C y * MvPolynomial.X false
  simpa [p] using h a b p (fun l => by simpa [p] using e l)

private def word (H : I → HPath) : List (Letter I) → P →ₐ[k] P
  | [] => AlgHom.id k P
  | s :: l =>
    ((Polynomial.eval₂AlgHom (AlgHom.id k P) (algebraMap k P (s.2 : k))
      (fun _ => Commute.all _ _)).comp (H s.1)).comp (word H l)

private theorem word_apply (l : List (Letter I)) (a : P) : word H l a = act H l a := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [word,AlgHom.comp_apply,ih]
    rfl

variable {J : Type} {g : J → P}

/-- Finite word measurements interpolate the generic values on any finite
list of generators of the underlying vector space. -/
def Samples (H : I → HPath) (g : J → P) : Prop :=
  ∀ s : Finset J, ∃ (T : Type) (_ : Fintype T) (w : T → List (Letter I)) (c : T → ℂ),
    ∀ i ∈ s, genericPoint (g i) = ∑ j, c j * (act H (w j) (g i) : ℂ)

private theorem finite_test {A B F : Type*} [Field F] [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] {g : J → A} (f : A →ₐ[F] B)
    (hg : Submodule.span F (Set.range g) = ⊤) (a : A) :
    ∃ s : Finset J, ∀ L : A →ₗ[F] B, (∀ i ∈ s, f (g i) = L (g i)) →
      f a = L a := by
  classical
  have ha : a ∈ Submodule.span F (Set.range g) := by rw [hg]; trivial
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨{i},fun _ h => h i (Finset.mem_singleton_self _)⟩
  | zero => exact ⟨∅,fun L _ => by rw [map_zero,map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    refine ⟨s ∪ t,fun L h => ?_⟩
    rw [map_add,map_add,hs L (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht L (fun i hi => h i (Finset.mem_union_right _ hi))]
  | smul c a _ ha =>
    obtain ⟨s,hs⟩ := ha
    exact ⟨s,fun L h => by rw [map_smul,map_smul,hs L h]⟩

theorem Samples.linear (h : Samples H g) (hg : Submodule.span k (Set.range g) = ⊤) :
    LinearOrbit H := by
  classical
  intro a b x y he
  obtain ⟨s,hs⟩ := finite_test genericPoint hg a
  obtain ⟨t,ht⟩ := finite_test genericPoint hg b
  obtain ⟨T,_,w,c,hc⟩ := h (s ∪ t)
  let L : P →ₗ[k] ℂ := ∑ j, c j • (P.val.comp (word H (w j))).toLinearMap
  have hL (z : P) : L z = ∑ j, c j * (act H (w j) z : ℂ) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,
      AlgHom.comp_apply,word_apply,smul_eq_mul]
    rfl
  have hG (i) (hi : i ∈ s ∪ t) : genericPoint (g i) = L (g i) := by rw [hL,hc i hi]
  rw [hs L (fun i hi => hG i (Finset.mem_union_left _ hi)),
    ht L (fun i hi => hG i (Finset.mem_union_right _ hi)),hL,hL,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_left_comm x,mul_left_comm y,← mul_add,he,mul_zero]

/-- A nonsingular matrix of word values is a certificate involving only
the action on the original numerical ring. -/
def WordMatrices (H : I → HPath) (g : J → P) [DecidableEq J] : Prop :=
  ∀ s : Finset J, ∃ w : s → List (Letter I),
    IsUnit (Matrix.of fun i j : s => (act H (w j) (g i.val) : ℂ))

theorem WordMatrices.samples [DecidableEq J] (h : WordMatrices H g) : Samples H g := by
  intro s
  obtain ⟨w,hw⟩ := h s
  let M := Matrix.of fun i j : s => (act H (w j) (g i.val) : ℂ)
  let b : s → ℂ := fun i => genericPoint (g i.val)
  let c := M⁻¹.mulVec b
  have hM : IsUnit M := hw
  have e : M.mulVec c = b := by
    rw [show c = M⁻¹.mulVec b from rfl,Matrix.mulVec_mulVec,
      M.mul_nonsing_inv (M.isUnit_iff_isUnit_det.mp hM),Matrix.one_mulVec]
  refine ⟨s,inferInstance,w,c,fun i hi => ?_⟩
  have he := congrFun e.symm (⟨i,hi⟩ : s)
  simpa only [M,b,Matrix.mulVec,dotProduct,Matrix.of_apply,mul_comm] using he

theorem WordMatrices.linear [DecidableEq J] (h : WordMatrices H g)
    (hg : Submodule.span k (Set.range g) = ⊤) : LinearOrbit H :=
  h.samples.linear hg

/-- Specialize one polynomial direction over a complex realization. -/
def complexStep (H : I → HPath) (g : P →ₐ[k] ℂ) (i : I) (z : ℂ) : P →ₐ[k] ℂ :=
  (Polynomial.eval₂AlgHom g z (fun _ => Commute.all _ _)).comp (H i)

/-- The points obtained by arbitrary finite words with complex parameters. -/
inductive WordPoint (H : I → HPath) : (P →ₐ[k] ℂ) → Prop where
  | start : WordPoint H P.val
  | next {g : P →ₐ[k] ℂ} (h : WordPoint H g) (i : I) (z : ℂ) : WordPoint H (complexStep H g i z)

/-- Algebraic reachability of each chosen pair. The witnessing word may
depend on the two elements and may have zero parameters. -/
def ComplexOrbit (H : I → HPath) : Prop :=
  ∀ a b : P, ∃ g : P →ₐ[k] ℂ, WordPoint H g ∧
    g a = genericPoint a ∧ g b = genericPoint b

private theorem dense_units :
    DenseRange (fun u : kˣ => algebraMap k ℂ (u : k)) := by
  have hd : Dense (Set.range (algebraMap k ℂ)) := by
    intro z
    have h (a b : ℝ) : (a : ℂ) + b * Complex.I ∈ closure (Set.range (algebraMap k ℂ)) := by
      refine DenseRange.induction_on₂ (Rat.denseRange_cast (𝕜 := ℝ))
        (p := fun (x y : ℝ) => (x : ℂ) + y * Complex.I ∈ closure (Set.range (algebraMap k ℂ)))
        ?_ ?_ a b
      · exact isClosed_closure.preimage ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      · intro x y
        refine subset_closure ⟨(x : k) + y * Galois.i,?_⟩
        rw [map_add,map_mul,map_ratCast,map_ratCast,Complex.ofReal_ratCast,Complex.ofReal_ratCast]
        rfl
    simpa only [Complex.re_add_im] using h z.re z.im
  apply (hd.sdiff_singleton 0).mono
  rintro _ ⟨⟨a,rfl⟩,ha⟩
  have hn : a ≠ 0 := fun e => ha (by simp [e])
  exact ⟨Units.mk0 a hn,rfl⟩

private def orbitPairs (H : I → HPath) (a b : P) : Set (ℂ × ℂ) :=
  {p | ∃ l : List (Letter I), ((act H l a : ℂ),(act H l b : ℂ)) = p}

private theorem eval_complex (g : P →ₐ[k] ℂ) (i : I) (u : kˣ) (x : P) :
    (H i x).eval₂ g.toRingHom (algebraMap k ℂ (u : k)) =
      g ((H i x).eval (algebraMap k P (u : k))) := by
  rw [← g.commutes]
  exact Polynomial.eval₂_at_apply g.toRingHom _

private theorem WordPoint.approx {g : P →ₐ[k] ℂ} (h : WordPoint H g) (a b : P) :
    (g a,g b) ∈ closure (orbitPairs H a b) := by
  induction h generalizing a b with
  | start => exact subset_closure ⟨[],rfl⟩
  | @next g h i z ih =>
    let F (z : ℂ) := ((H i a).eval₂ g.toRingHom z,(H i b).eval₂ g.toRingHom z)
    change F z ∈ closure (orbitPairs H a b)
    refine dense_units.induction_on z ?_ ?_
    · exact isClosed_closure.preimage (((H i a).continuous_eval₂ g.toRingHom).prodMk
        ((H i b).continuous_eval₂ g.toRingHom))
    · intro u
      unfold F
      rw [eval_complex,eval_complex]
      refine closure_mono ?_ (ih _ _)
      rintro _ ⟨l,rfl⟩
      refine ⟨l ++ [(i,u)],?_⟩
      simp only [act,List.foldr_append,List.foldr_cons,List.foldr_nil]

/-- Algebraic reachability by complex words entails approximation by words
using only nonzero algebraic parameters. -/
theorem ComplexOrbit.pairOrbit (h : ComplexOrbit H) : PairOrbit H := by
  intro a b
  obtain ⟨g,hg,ha,hb⟩ := h a b
  rw [← ha,← hb]
  exact hg.approx a b

theorem ComplexOrbit.linear (h : ComplexOrbit H) : LinearOrbit H := h.pairOrbit.linear

end
end PeriodFactor.Numbers.HodgeWords

