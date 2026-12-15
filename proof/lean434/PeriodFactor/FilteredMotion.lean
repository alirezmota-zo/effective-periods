import PeriodFactor.NumericalMotion
import PeriodFactor.LinearCompactness
import PeriodFactor.Subfamily

/-!
# Global coordinates from independent finite unipotent motions

A test involves only a finite-dimensional subspace containing a given
finite sample. The motion preserves products when all three entries belong
to the subspace. Its positive differences at sampled entries must belong
to fixed finite-dimensional spans of earlier elements. Neither an action
on the whole ring nor compatibility between tests is required.

The binomial formula interpolates the iterates. Their first coefficients
obey the product rule. Linear interpolation extends evaluation of eventually
constant scalar families, and the prescribed finite spans make this scalar
operation vector-valued. Well-founded descent then proves local nilpotence.
-/

namespace PeriodFactor.FilteredMotion
noncomputable section
open Polynomial Finset
variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Only one discrete step on a finite-dimensional space is tested. -/
structure Step (k A : Type*) [Field k] [CommRing A] [Algebra k A] where
  U : Submodule k A
  finite : FiniteDimensional k U
  N : Module.End k U
  bound : ℕ
  vanish : N ^ bound = 0
  products : ∀ u v w : U, (u : A) * (v : A) = (w : A) →
    (↑((N + 1) u) : A) * ↑((N + 1) v) = ↑((N + 1) w)

namespace Step
variable (T : Step k A)

private def basisPoly (k : Type*) [Field k] (m : ℕ) : k[X] :=
  C (m.factorial : k)⁻¹ * descPochhammer k m

private def curve (u : T.U) : A[X] :=
  ∑ m ∈ range T.bound, (basisPoly k m).map (algebraMap k A) * C (((T.N ^ m) u) : A)

variable [CharZero k]

private theorem at_nat (u : T.U) (n : ℕ) :
    (T.curve u).eval (n : A) = ↑(((T.N + 1) ^ n) u) := by
  rw [Commute.add_pow (Commute.one_right T.N),LinearMap.sum_apply,curve,eval_finset_sum]
  change _ = T.U.subtype (∑ m ∈ range (n+1), _)
  rw [map_sum]
  have term (m : ℕ) :
      (((basisPoly k m).map (algebraMap k A)) * C (((T.N ^ m) u) : A)).eval (n : A) =
        T.U.subtype ((T.N ^ m * 1 ^ (n-m) * (n.choose m : Module.End k T.U)) u) := by
    rw [eval_mul,eval_C,one_pow,mul_one,Module.End.mul_apply,Module.End.natCast_apply,
      map_nsmul,map_nsmul,nsmul_eq_mul]
    have hm := Polynomial.eval_map_apply (p := basisPoly k m) (algebraMap k A) (n : k)
    rw [map_natCast,basisPoly,ExpOrbit.binomial_eval,map_natCast] at hm
    rw [basisPoly,hm]
    rfl
  simp_rw [term]
  rcases le_total (n+1) T.bound with hn|hn
  · symm
    refine sum_subset (range_mono hn) ?_
    intro m _ hm
    have hnm := Nat.lt_of_succ_le (Nat.le_of_not_lt (mt mem_range.mpr hm))
    rw [Nat.choose_eq_zero_of_lt hnm,Nat.cast_zero,mul_zero,LinearMap.zero_apply,
      map_zero]
  · refine sum_subset (range_mono hn) ?_
    intro m _ hm
    have hl := Nat.le_of_not_lt (mt mem_range.mpr hm)
    rw [pow_eq_zero_of_le hl T.vanish,zero_mul,zero_mul,LinearMap.zero_apply,map_zero]

private def tangent (u : T.U) : A := (T.curve u).coeff 1

omit [CharZero k] in
private theorem tangent_mem (u : T.U) (W : Submodule k A)
    (h : ∀ m < T.bound, 0 < m → (↑((T.N ^ m) u) : A) ∈ W) :
    T.tangent u ∈ W := by
  rw [tangent,curve,finset_sum_coeff]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [coeff_mul_C,coeff_map,← Algebra.smul_def]
  by_cases hz : m = 0
  · subst m
    simp [basisPoly,coeff_one]
  exact W.smul_mem _ (h m (mem_range.mp hm) (Nat.pos_of_ne_zero hz))

variable [IsDomain A] [CharZero A]

private theorem poly_ext {p q : A[X]} (h : ∀ n : ℕ, p.eval (n : A) = q.eval (n : A)) :
    p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := A))).mono
  rintro _ ⟨n,rfl⟩
  exact h n

private theorem tangent_add (u v : T.U) : T.tangent (u+v) = T.tangent u + T.tangent v := by
  have he : T.curve (u+v) = T.curve u + T.curve v := by
    apply poly_ext
    intro n
    rw [eval_add,at_nat,at_nat,at_nat,map_add,Submodule.coe_add]
  rw [tangent,tangent,tangent,he,coeff_add]

private theorem tangent_prod (u v w : T.U) (h : (u : A) * (v : A) = (w : A)) :
    T.tangent w = (u : A) * T.tangent v + T.tangent u * (v : A) := by
  have he : T.curve w = T.curve u * T.curve v := by
    apply poly_ext
    intro n
    rw [eval_mul,at_nat,at_nat,at_nat]
    induction n with
    | zero => simpa using h.symm
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,Module.End.mul_apply]
      exact (T.products _ _ _ ih.symm).symm
  have h0 (a : T.U) : (T.curve a).coeff 0 = (a : A) := by
    simpa [coeff_zero_eq_eval_zero] using T.at_nat a 0
  rw [tangent,tangent,tangent,he,mul_coeff_one,h0,h0]

private theorem tangent_drift (u : T.U) (hu : T.N (T.N u) = 0) :
    T.tangent u = (T.N u : A) := by
  have he : T.curve u = C (u : A) + X * C (T.N u : A) := by
    apply poly_ext
    intro n
    rw [at_nat,eval_add,eval_C,eval_mul,eval_X,eval_C]
    have h : ((T.N + 1)^n) u = u + n • T.N u := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',Module.End.mul_apply,ih,LinearMap.add_apply,map_add,map_nsmul,
          hu,smul_zero,add_zero,Module.End.one_apply,succ_nsmul]
        ac_rfl
    rw [h,Submodule.coe_add,Submodule.coe_smul_of_tower,nsmul_eq_mul]
  simp [tangent,he]

end Step

/-- A finite set of lower terms is fixed separately for each element of A.
The test is only on the sample. The step, its ambient subspace and its
nilpotence bound may all depend on that sample. -/
structure Tests (k : Type*) [Field k] [Algebra k A] (v d : σ → A) where
  rank : A → ℕ
  lower : A → Finset A
  earlier : ∀ a, ∀ b ∈ lower a, rank b < rank a
  test : ∀ s : Finset A, ∃ T : Step k A,
    (∀ a ∈ s, a ∈ T.U) ∧
    (∀ u : T.U, (u : A) ∈ s → ∀ m < T.bound, 0 < m →
      (↑((T.N ^ m) u) : A) ∈ Submodule.span k ↑(lower u)) ∧
    (∀ i, v i ∈ s → ∀ u : T.U, (u : A) = v i →
      (T.N u : A) = d i ∧ T.N (T.N u) = 0)

namespace Tests
variable {v d : σ → A} (H : Tests k v d)
variable [CharZero k] [IsDomain A] [CharZero A]

/-- Linearize one finite motion. Only identities entirely inside the finite
sample are demanded of the resulting partial derivative. -/
private theorem local_data (s : Finset A) :
    ∃ D : A → A, (∀ a, D a ∈ Submodule.span k ↑(H.lower a)) ∧
      (∀ a b, a ∈ s → b ∈ s → a+b ∈ s → D (a+b) = D a + D b) ∧
      (∀ a b, a ∈ s → b ∈ s → a*b ∈ s → D (a*b) = a * D b + D a * b) ∧
      (∀ i, v i ∈ s → d i ∈ s → D (v i) = d i ∧ D (d i) = 0) := by
  classical
  obtain ⟨T,ht,hl,hv⟩ := H.test s
  let D := fun a : A => if ha : a ∈ s then T.tangent ⟨a,ht a ha⟩ else 0
  have e (u : T.U) (hu : (u : A) ∈ s) : D u = T.tangent u := dif_pos hu
  refine ⟨D,?_,?_,?_,?_⟩
  · intro a
    by_cases ha : a ∈ s
    · rw [e ⟨a,ht a ha⟩ ha]
      exact T.tangent_mem ⟨a,ht a ha⟩ _ (hl ⟨a,ht a ha⟩ ha)
    · rw [show D a = 0 from dif_neg ha]
      exact Submodule.zero_mem _
  · intro a b ha hb hab
    simp only [D,dif_pos ha,dif_pos hb,dif_pos hab]
    exact T.tangent_add ⟨a,ht a ha⟩ ⟨b,ht b hb⟩
  · intro a b ha hb hab
    simp only [D,dif_pos ha,dif_pos hb,dif_pos hab]
    exact T.tangent_prod ⟨a,ht a ha⟩ ⟨b,ht b hb⟩ ⟨a*b,ht _ hab⟩ rfl
  · intro i hi hd
    let u : T.U := ⟨v i,ht _ hi⟩
    obtain ⟨hu,hz⟩ := hv i hi u rfl
    refine ⟨(e u hi).trans ((T.tangent_drift u hz).trans hu),?_⟩
    have hh : (T.N u : A) ∈ s := by rw [hu]; exact hd
    rw [← hu,e (T.N u) hh,T.tangent_drift (T.N u) (by rw [hz,map_zero]),hz]
    rfl

end Tests

/-- A linear way to read eventual values from arbitrary scalar families.
No positivity or multiplicative property is needed. -/
private theorem scalar_reader (k A : Type*) [Field k] :
    ∃ L : (Finset A → k) →ₗ[k] k, ∀ (f : Finset A → k) (c : k) (s : Finset A),
      (∀ t, s ⊆ t → f t = c) → L f = c := by
  classical
  let E := {e : (Finset A → k) × k // ∃ s : Finset A, ∀ t, s ⊆ t → e.1 t = e.2}
  let bound := fun e : E => e.property.choose
  have hf (s : Finset E) : ∃ L : (Finset A → k) →ₗ[k] k,
      ∀ e ∈ s, L e.val.1 = e.val.2 := by
    exact ⟨LinearMap.proj (s.biUnion bound),
      fun e he => e.property.choose_spec _ (subset_biUnion_of_mem bound he)⟩
  obtain ⟨L,hL⟩ := linear_interpolation (k := k) (fun e : E => e.val.1)
    (fun e => e.val.2) hf
  exact ⟨L,fun f c s h => hL ⟨(f,c),s,h⟩⟩

private theorem dual_ext {a b : A} (h : ∀ l : A →ₗ[k] k, l a = l b) : a = b := by
  let e := Module.Free.chooseBasis k A
  apply e.repr.injective
  ext i
  exact h (e.coord i)

private theorem read_vector (L : (Finset A → k) →ₗ[k] k)
    (f : Finset A → A) (S : Finset A) (h : ∀ t, f t ∈ Submodule.span k (S : Set A)) :
    ∃ a ∈ Submodule.span k (S : Set A),
      ∀ l : A →ₗ[k] k, l a = L (fun t => l (f t)) := by
  choose c _ hc using fun t => Submodule.mem_span_finset.mp (h t)
  refine ⟨∑ b ∈ S, L (fun t => c t b) • b,?_,?_⟩
  · exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span hb)
  intro l
  have eq : (fun t => l (f t)) = ∑ b ∈ S, (l b) • (fun t => c t b) := by
    funext t
    rw [← hc t,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,
      smul_eq_mul,mul_comm]
  rw [eq,map_sum,map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,mul_comm]

namespace Tests
variable {v d : σ → A} (H : Tests k v d)
variable [CharZero k] [IsDomain A] [CharZero A]

/-- Combine unrelated local motions. Taking the linear reader after every
linear functional makes multiplication by a fixed element commute with it. -/
theorem assemble :
    ∃ D : A → A, (∀ a, D a ∈ Submodule.span k ↑(H.lower a)) ∧
      (∀ a b, D (a+b) = D a + D b) ∧
      (∀ a b, D (a*b) = a * D b + D a * b) ∧
      (∀ i, D (v i) = d i ∧ D (d i) = 0) := by
  classical
  choose F hl ha hm hv using H.local_data
  obtain ⟨L,hL⟩ := scalar_reader k A
  have same (f g : Finset A → k) (s : Finset A) (he : ∀ t, s ⊆ t → f t = g t) :
      L f = L g := by
    rw [← sub_eq_zero,← map_sub]
    exact hL _ _ s fun t ht => sub_eq_zero.mpr (he t ht)
  choose D hd he using fun a => read_vector L (fun t => F t a) (H.lower a) (fun t => hl t a)
  refine ⟨D,hd,?_,?_,?_⟩
  · intro a b
    apply dual_ext (k := k)
    intro l
    rw [map_add,he,he,he,← map_add]
    apply same _ _ {a,b,a+b}
    intro t ht
    simp only [Pi.add_apply,ha t a b (ht (by simp)) (ht (by simp)) (ht (by simp)),map_add]
  · intro a b
    apply dual_ext (k := k)
    intro l
    rw [map_add,he,mul_comm (D a)]
    change L _ = (l.comp (LinearMap.mul k A a)) (D b) + (l.comp (LinearMap.mul k A b)) (D a)
    rw [he,he,← map_add]
    apply same _ _ {a,b,a*b}
    intro t ht
    change l (F t (a*b)) = l (a * F t b) + l (b * F t a)
    rw [hm t a b (ht (by simp)) (ht (by simp)) (ht (by simp)),map_add,mul_comm (F t a)]
  · intro i
    constructor
    · apply dual_ext (k := k)
      intro l
      rw [he]
      apply hL _ _ {v i,d i}
      intro t ht
      exact congrArg l (hv t i (ht (by simp)) (ht (by simp))).1
    · apply dual_ext (k := k)
      intro l
      rw [he]
      apply hL _ _ {v i,d i}
      intro t ht
      exact congrArg l (hv t i (ht (by simp)) (ht (by simp))).2

variable [Algebra ℚ k] [Algebra.IsSeparable ℚ k] [Algebra ℚ A]

include H in
theorem infinitesimal : ∃ D : Module.End ℚ A, LocalExp.Leibniz D ∧
    (∀ a, LocalExp.Dies D a) ∧ ∀ i, D (v i) = d i ∧ D (d i) = 0 := by
  obtain ⟨F,hF,ha,hm,hv⟩ := H.assemble
  let f : A →+ A := {
    toFun := F
    map_add' := ha
    map_zero' := by simpa using (ha 0 0).symm }
  let D : Module.End ℚ A := { f with map_smul' := map_rat_smul f }
  have hD : LocalExp.Leibniz D := hm
  refine ⟨D,hD,?_,hv⟩
  apply hD.triangular (K := k) id H.rank
  · apply top_unique
    intro a _
    exact Algebra.subset_adjoin ⟨a,rfl⟩
  · intro a
    let S := Algebra.adjoin k (id '' {b | H.rank b < H.rank a})
    have hle : Submodule.span k ↑(H.lower a) ≤ S.toSubmodule := by
      apply Submodule.span_le.mpr
      intro b hb
      exact Algebra.subset_adjoin ⟨b,H.earlier a b hb,rfl⟩
    exact hle (hF a)

end Tests
/-- A single motion with formal indeterminates handles all directions
visible in the given sample. The extra label is the fixed Tate element. -/
abbrev CoordinateTests (k : Type*) [Field k] [Algebra k A] (y : σ → A) (τ : A) :=
  Tests k (fun i : Option σ => MvPolynomial.C (i.elim τ y))
    (fun i => i.elim 0 (MvPolynomial.X : σ → MvPolynomial σ A))

theorem pencil [Algebra ℚ k] [Algebra.IsSeparable ℚ k] [CharZero k] [Algebra ℚ A]
    [IsDomain A] [CharZero A] {y : σ → A} {τ : A} (H : CoordinateTests k y τ) :
    Nonempty (Pencil y τ) := by
  obtain ⟨D,hd,hn,hx⟩ := H.infinitesimal
  exact ⟨⟨D,hd,hn,fun i => (hx (some i)).2,fun i => (hx (some i)).1,(hx none).1⟩⟩

end
end PeriodFactor.FilteredMotion

namespace PeriodFactor.Numbers
open FilteredMotion

/-- The same finite tests for the large family supply the selected
coordinates for the smaller subalgebra. -/
theorem mixed_of_filtered {σ ρ : Type} {y : σ → P} (small : ρ ↪ σ)
    (H : CoordinateTests k y tau)
    (full : (P.val.comp (present k tau y)).range = iterated)
    (part : (P.val.comp (present k tau (y ∘ small))).range = zetaLog)
    (names : Named (y ∘ small)) : MixedCoordinates := by
  obtain ⟨p⟩ := pencil H
  let Q : Coordinates iterated σ :=
    ⟨y,p.transport,fun c => p.fixed c,p.fixed_tau,full⟩
  exact ⟨ρ,σ,⟨Q.subfamily small part,names⟩,⟨Q⟩⟩

end PeriodFactor.Numbers
