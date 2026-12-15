import PeriodFactor.OrbitRotation

/-!
# Gluing finite comparison tables by polynomial relations

A comparison table supplies a tuple of coordinates on a common word group.
Only joint enlargements are needed. The tuple at the identity may contain
coordinates outside the effective ring. No transition maps of period rings
or simultaneous algebraic trivializations are part of the input.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial OrbitDegree Galois FiniteMotion

variable {I G : Type*} [Group G]

def Refines {ι κ : Type} (x : G → ι → ℂ) (y : G → κ → ℂ) : Prop :=
  ∀ i, ∃ p : MvPolynomial κ k, ∀ g, x g i = aeval (y g) p

omit [Group G] in
theorem Refines.lift {ι κ : Type} {x : G → ι → ℂ} {y : G → κ → ℂ}
    (h : Refines x y) (p : MvPolynomial ι k) :
    ∃ q : MvPolynomial κ k, ∀ g, aeval (x g) p = aeval (y g) q := by
  choose t ht using h
  refine ⟨aeval t p,fun g => ?_⟩
  rw [comp_aeval_apply,show (fun i => aeval (y g) (t i)) = x g from
    funext fun i => (ht i g).symm]

structure OrbitTables (I G : Type*) [Group G] where
  ν : I → ℂˣ → G
  one : ∀ i, ν i 1 = 1
  label : I → Γ
  dir : Γ → I
  section_dir : ∀ γ, label (dir γ) = γ
  J : Type
  ι : J → Type
  [fin : ∀ j, Fintype (ι j)]
  x : ∀ j, G → ι j → ℂ
  joint : ∀ j l, ∃ u, Refines (x j) (x u) ∧ Refines (x l) (x u)
  capture : ∀ a : P, ∃ j, ∃ p : MvPolynomial (ι j) k, aeval (x j 1) p = (a : ℂ)
  generic : ∀ j (p : MvPolynomial (ι j) k), aeval (x j 1) p = 0 →
    ∀ g, aeval (x j g) p = 0
  poly : ∀ j i, Sliced ν (fun g => x j g i)
  tate : ∃ j, ∃ i : ι j, x j 1 i = (tau : ℂ) ∧ (∀ g, x j g i ≠ 0) ∧
    ∀ g h l (t : ℂˣ), x j (g * ν l t * h) i = (t : ℂ) * x j (g*h) i

attribute [instance] OrbitTables.fin

namespace OrbitTables
variable (T : OrbitTables I G)

def F (a : P) (g : G) : ℂ :=
  aeval (T.x (T.capture a).choose g) (T.capture a).choose_spec.choose

theorem read (a : P) {j} (p : MvPolynomial (T.ι j) k) (h : aeval (T.x j 1) p = (a:ℂ))
    (g : G) : T.F a g = aeval (T.x j g) p := by
  let l := (T.capture a).choose
  let q := (T.capture a).choose_spec.choose
  have e : aeval (T.x l 1) q = (a : ℂ) := (T.capture a).choose_spec.choose_spec
  obtain ⟨u,hl,hj⟩ := T.joint l j
  obtain ⟨r,hr⟩ := hl.lift q
  obtain ⟨s,hs⟩ := hj.lift p
  have hz : aeval (T.x u 1) (r-s) = 0 := by rw [map_sub,← hr,← hs,e,h,sub_self]
  change aeval (T.x l g) q = _
  rw [hr,hs,← sub_eq_zero,← map_sub]
  exact T.generic _ _ hz g

theorem pair (a b : P) :
    ∃ j, ∃ p q : MvPolynomial (T.ι j) k,
    aeval (T.x j 1) p = (a : ℂ) ∧ aeval (T.x j 1) q = (b : ℂ) := by
  obtain ⟨l,p,hp⟩ := T.capture a
  obtain ⟨r,q,hq⟩ := T.capture b
  obtain ⟨u,hl,hr⟩ := T.joint l r
  obtain ⟨p',hp'⟩ := hl.lift p
  obtain ⟨q',hq'⟩ := hr.lift q
  exact ⟨u,p',q',(hp' 1).symm.trans hp,(hq' 1).symm.trans hq⟩

theorem scalar (c : k) (g : G) : T.F (algebraMap k P c) g = algebraMap k ℂ c := by
  obtain ⟨j,_,_⟩ := T.capture 0
  rw [T.read (j := j) _ (C c) (by rw [aeval_C]; rfl),aeval_C]

def φ (g : G) : P →ₐ[k] ℂ where
  toFun a := T.F a g
  map_one' := by simpa using T.scalar 1 g
  map_zero' := by simpa using T.scalar 0 g
  commutes' c := T.scalar c g
  map_add' a b := by
    obtain ⟨j,p,q,hp,hq⟩ := T.pair a b
    rw [T.read _ (p+q) (by rw [map_add,hp,hq]; rfl),map_add,T.read _ p hp,T.read _ q hq]
  map_mul' a b := by
    obtain ⟨j,p,q,hp,hq⟩ := T.pair a b
    rw [T.read _ (p*q) (by rw [map_mul,hp,hq]; rfl),map_mul,T.read _ p hp,T.read _ q hq]

theorem sliced (j) (p : MvPolynomial (T.ι j) k) :
    Sliced T.ν (fun g => aeval (T.x j g) p) := by
  intro g h i
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C (algebraMap k ℂ c),fun _ => by simp only [Polynomial.eval_C,aeval_C]⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s,fun t => by simp only [Polynomial.eval_add,hr,hs,map_add]⟩
  | mul_X p l hp =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := T.poly j l g h i
    exact ⟨r*s,fun t => by simp only [Polynomial.eval_mul,hr,hs,map_mul,aeval_X]⟩

def orbit : OrbitRead I G where
  ν := T.ν
  one := T.one
  label := T.label
  dir := T.dir
  section_dir := T.section_dir
  φ := T.φ
  start := by
    apply AlgHom.ext
    intro a
    exact (T.capture a).choose_spec.choose_spec
  nonzero := by
    intro g
    obtain ⟨j,i,e,h,_⟩ := T.tate
    change T.F tau g ≠ 0
    rw [T.read _ (X i) (by rw [aeval_X,e]),aeval_X]
    exact h g
  scale := by
    intro g h l t
    obtain ⟨j,i,e,_,ht⟩ := T.tate
    have r (u) : T.φ u tau = T.x j u i := by
      change T.F tau u = _
      rw [T.read _ (X i) (by rw [aeval_X,e]),aeval_X]
    rw [r,r,ht]
  poly := by
    intro a
    obtain ⟨j,p,hp⟩ := T.capture a
    have e : (fun g => T.φ g a) = (fun g => aeval (T.x j g) p) := funext (T.read a p hp)
    rw [e]
    exact T.sliced j p

/-- At parameter 2 each table transforms by a matrix. The matrices
at different labels are Galois conjugates of a single matrix. -/
structure MatrixAction (T : OrbitTables I G) where
  σ : I → ℂ →+* ℂ
  restrict : ∀ i (v : k), σ i (algebraMap k ℂ v) = T.label i v
  A : ∀ j, I → T.ι j → T.ι j → ℂ
  constant : ∀ j i i' u v, σ i (A j i u v) = σ i' (A j i' u v)
  step : ∀ j i (g : words T.ν) u,
    T.x j (T.ν i twoUnit * g) u = ∑ v, A j i u v * T.x j g v

def Density : Prop :=
  ∀ j (f : MvPolynomial (T.ι j) ℂ), (∀ g : words T.ν, aeval (T.x j g) f = 0) →
    ∀ y : T.ι j → k, Point (T.x j 1) y → aeval (algebraMap k ℂ ∘ y) f = 0

theorem densePairs (M : T.MatrixAction) (H : T.Density) : T.orbit.DensePairs := by
  intro a b _
  obtain ⟨j,p,q,hp,hq⟩ := T.pair a b
  let s (u : T.ι j) : MvPolynomial (T.ι j ⊕ (T.ι j × T.ι j)) k :=
    ∑ v, X (Sum.inr (u,v)) * X (Sum.inl v)
  let z (i : I) (uv : T.ι j × T.ι j) := M.A j i uv.1 uv.2
  refine ⟨{ ι := T.ι j
            x := fun g => T.x j g
            p := p
            q := q
            left := fun g => T.read a p hp g
            right := fun g => T.read b q hq g
            dense := H j
            J := T.ι j × T.ι j
            t := aeval s p
            z := z
            shift := ?_
            σ := M.σ
            restrict := M.restrict
            constant := fun i i' uv => M.constant j i i' uv.1 uv.2 }⟩
  intro i g
  change T.F a (T.ν i twoUnit * g) = aeval (Sum.elim (T.x j g) (z i)) (aeval s p)
  rw [T.read _ p hp,comp_aeval_apply]
  have e : (fun u => aeval (Sum.elim (T.x j g) (z i)) (s u)) = T.x j (T.ν i twoUnit * g) := by
    funext u
    rw [M.step j i g u]
    simp only [s,z,map_sum,map_mul,aeval_X,Sum.elim_inr,Sum.elim_inl]
  rw [e]

variable [Group I]

def weights (M : T.MatrixAction) (H : T.Density) (R : T.orbit.PolarizedReadings)
    (C : T.orbit.Rotations) : TateWeights :=
  OrbitRead.numericalWeights R (T.densePairs M H) C

theorem target (M : T.MatrixAction) (H : T.Density) (R : T.orbit.PolarizedReadings)
    (C : T.orbit.Rotations) (W : WeightedCover P tau) (q : MixedCoordinates) : Target :=
  target_of_weights (T.weights M H R C) W q

end OrbitTables
end PeriodFactor.Numbers
