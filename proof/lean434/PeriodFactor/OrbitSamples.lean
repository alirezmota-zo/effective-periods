import PeriodFactor.OrbitWeights
import PeriodFactor.LinearCompactness

/-!
# Algebraic samples from dense comparison coordinates

The coordinates may include inverse matrix entries. Only the reading at
parameter 2 needs an explicit formula for the translated point. Its extra
variables become constant upon applying the indicated field maps.
-/

noncomputable section
namespace PeriodFactor.Numbers.OrbitRead
open FiniteMotion OrbitDegree MvPolynomial

variable {I G : Type*} [Group G] {D : OrbitRead I G} {a b : P}

structure Coordinates (D : OrbitRead I G) (a b : P) where
  ι : Type
  [fin : Fintype ι]
  x : words D.ν → ι → ℂ
  p : MvPolynomial ι k
  q : MvPolynomial ι k
  left : ∀ g : words D.ν, D.F a g = aeval (x g) p
  right : ∀ g : words D.ν, D.F b g = aeval (x g) q
  dense : ∀ f : MvPolynomial ι ℂ, (∀ g, aeval (x g) f = 0) →
    ∀ y : ι → k, Point (x 1) y → aeval (algebraMap k ℂ ∘ y) f = 0
  J : Type
  t : MvPolynomial (ι ⊕ J) k
  z : I → J → ℂ
  shift : ∀ i (g : words D.ν),
    D.F a (D.ν i twoUnit * g) = aeval (Sum.elim (x g) (z i)) t
  σ : I → ℂ →+* ℂ
  restrict : ∀ i (v : k), σ i (algebraMap k ℂ v) = D.label i v
  constant : ∀ i j l, σ i (z i l) = σ j (z j l)

attribute [instance] Coordinates.fin

namespace Coordinates
variable (T : D.Coordinates a b)

theorem extend (y : T.ι → k) (hy : Point (T.x 1) y) :
    ∃ L : (words D.ν → ℂ) →ₗ[ℂ] ℂ, ∀ f : MvPolynomial T.ι ℂ,
      L (fun g => aeval (T.x g) f) = aeval (algebraMap k ℂ ∘ y) f := by
  let A := (Pi.algHom ℂ (fun _ : words D.ν => ℂ)
    (fun g => aeval (R := ℂ) (T.x g))).toLinearMap
  let B := (aeval (R := ℂ) (algebraMap k ℂ ∘ y)).toLinearMap
  have hk : LinearMap.ker A ≤ LinearMap.ker B := by
    intro f hf
    exact T.dense f (fun g => congrFun (LinearMap.mem_ker.mp hf) g) y hy
  let L := ((LinearMap.ker A).liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := L.exists_extend
  refine ⟨g,fun f => ?_⟩
  have eq := LinearMap.congr_fun hg ⟨A f,f,rfl⟩
  change g (A f) = (LinearMap.ker A).liftQ B hk
    (A.quotKerEquivRange.symm ⟨A f,f,rfl⟩) at eq
  erw [LinearMap.quotKerEquivRange_symm_apply_image] at eq
  exact eq

def sub (i : I) : MvPolynomial T.ι ℂ :=
  aeval (Sum.elim X (fun l => C (T.z i l))) T.t

theorem eval_sub (i : I) (u : T.ι → ℂ) :
    aeval u (T.sub i) = aeval (Sum.elim u (T.z i)) T.t := by
  let ψ := (aeval (R := ℂ) u).restrictScalars k
  change ψ (aeval (Sum.elim X (fun l => C (T.z i l))) T.t) = _
  rw [comp_aeval_apply]
  congr 2
  funext j
  cases j <;> simp [ψ]

theorem finite_twist (y : T.ι → k) (p : MvPolynomial (T.ι ⊕ T.J) k) :
    ∃ s : Finset k, ∀ i j, (∀ v ∈ s, D.label i v = D.label j v) →
      T.σ i (aeval (Sum.elim (algebraMap k ℂ ∘ y) (T.z i)) p) =
      T.σ j (aeval (Sum.elim (algebraMap k ℂ ∘ y) (T.z j)) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{c},fun i j h => ?_⟩
    rw [aeval_C,aeval_C,T.restrict,T.restrict,h c (Finset.mem_singleton_self _)]
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨s ∪ t,fun i j h => ?_⟩
    rw [map_add,map_add,map_add,map_add,hs i j (fun z hz => h z (Finset.mem_union_left _ hz)),
      ht i j (fun z hz => h z (Finset.mem_union_right _ hz))]
  | mul_X p l hp =>
    obtain ⟨s,hs⟩ := hp
    cases l with
    | inl l =>
      refine ⟨insert (y l) s,fun i j h => ?_⟩
      rw [map_mul,map_mul,map_mul,map_mul,
        hs i j (fun z hz => h z (Finset.mem_insert_of_mem hz)),aeval_X,aeval_X]
      simp only [Sum.elim_inl,Function.comp_apply,T.restrict,h (y l) (Finset.mem_insert_self _ _)]
    | inr l =>
      refine ⟨s,fun i j h => ?_⟩
      rw [map_mul,map_mul,map_mul,map_mul,hs i j h,aeval_X,aeval_X,Sum.elim_inr,
        Sum.elim_inr,T.constant i j l]

include T in
theorem sample (ha : a ≠ 0) : Nonempty (D.Sample a b) := by
  classical
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  have h : aeval (T.x 1) T.p ≠ 0 := by rw [← T.left]; exact D.initial_ne ha
  obtain ⟨y,hy,hp⟩ := FiniteMotion.exists_point T.p h
  obtain ⟨L,hL⟩ := T.extend y hy
  have he (p : MvPolynomial T.ι k) :
      L (fun g => aeval (T.x g) p) = algebraMap k ℂ (aeval y p) := by
    simpa only [aeval_map_algebraMap,aeval_algebraMap_apply] using
      hL (MvPolynomial.map (algebraMap k ℂ) p)
  let c := aeval y T.p
  have hn : algebraMap k ℂ c ≠ 0 := (map_ne_zero_iff _ (algebraMap k ℂ).injective).mpr hp
  refine ⟨⟨(algebraMap k ℂ c)⁻¹ • L,?_,?_,T.σ,?_⟩⟩
  · simp only [LinearMap.smul_apply,smul_eq_mul,T.left,he]
    exact inv_mul_cancel₀ hn
  · refine ⟨c⁻¹ * aeval y T.q,?_⟩
    simp only [LinearMap.smul_apply,smul_eq_mul,T.right,he]
    exact (by rw [map_mul,map_inv₀] : algebraMap k ℂ (c⁻¹ * aeval y T.q) =
      (algebraMap k ℂ c)⁻¹ * algebraMap k ℂ (aeval y T.q)).symm
  · obtain ⟨s,hs⟩ := T.finite_twist y T.t
    refine ⟨insert c s,fun i j hij => ?_⟩
    have e (l : I) : L (fun g : words D.ν => D.F a (D.ν l twoUnit * g)) =
        aeval (Sum.elim (algebraMap k ℂ ∘ y) (T.z l)) T.t := by
      simpa only [T.shift,T.eval_sub] using hL (T.sub l)
    simp only [LinearMap.smul_apply,smul_eq_mul,e,map_mul,map_inv₀,T.restrict,
      hij c (Finset.mem_insert_self _ _),hs i j (fun z hz => hij z (Finset.mem_insert_of_mem hz))]

end Coordinates

def DensePairs (D : OrbitRead I G) : Prop :=
  ∀ a b : P, a ≠ 0 → Nonempty (D.Coordinates a b)

theorem DensePairs.samples (h : D.DensePairs) : D.Samples := by
  intro a b ha
  obtain ⟨T⟩ := h a b ha
  exact T.sample ha

theorem target_of_dense (S : D.DensePairs) (H : D.Paired) (C : D.InverseColumns)
    (h : WeightedCover P tau) (q : MixedCoordinates) : Target :=
  D.target S.samples H C h q

end PeriodFactor.Numbers.OrbitRead
