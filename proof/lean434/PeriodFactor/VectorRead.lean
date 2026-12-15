import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Reading vector-valued coefficients from scalar measurements

A scalar rule with values in a direct sum extends to a linear rule on all
vector-valued maps. On finite-rank inputs it is characterised uniquely by
commuting with every scalar functional. No uniform rank bound or common
finite support for the family of inputs is needed.
-/

noncomputable section
namespace PeriodFactor.VectorRead

variable {k V A ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A]

/-- Every finite-rank map is a finite sum of rank-one maps. -/
private theorem finite_rank_mem (S : Submodule k (V →ₗ[k] A))
    (h : ∀ (f : V →ₗ[k] k) (a : A), f.smulRight a ∈ S)
    (r : V →ₗ[k] A) (hr : FiniteDimensional k (LinearMap.range r)) : r ∈ S := by
  let b := Module.finBasis k (LinearMap.range r)
  have hs : (∑ j, ((b.coord j).comp r.rangeRestrict).smulRight (b j : A)) = r := by
    apply LinearMap.ext
    intro v
    have hv := congrArg (fun x : LinearMap.range r => (x : A)) (b.sum_repr (r.rangeRestrict v))
    simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      Module.Basis.coord_apply, Submodule.coe_sum, Submodule.coe_smul] using! hv
  exact hs ▸ S.sum_mem (fun j _ => h ((b.coord j).comp r.rangeRestrict) (b j : A))

variable (q : (V →ₗ[k] k) →ₗ[k] (ι →₀ k))

/-- Split the injection into families of scalar measurements. For a rank-one
map, the measured family comes from a vector-valued direct sum by construction.
The same follows on their span by linearity. -/
theorem exists_lift :
    ∃ L : (V →ₗ[k] A) →ₗ[k] (ι →₀ A),
      ∀ r : V →ₗ[k] A, FiniteDimensional k (LinearMap.range r) →
        ∀ (e : A →ₗ[k] k) (i : ι), e (L r i) = q (e.comp r) i := by
  let J : (ι →₀ A) →ₗ[k] ((A →ₗ[k] k) → (ι →₀ k)) :=
    LinearMap.pi (fun e => Finsupp.mapRange.linearMap e)
  let Q : (V →ₗ[k] A) →ₗ[k] ((A →ₗ[k] k) → (ι →₀ k)) :=
    LinearMap.pi (fun e => q.comp (LinearMap.compRight k e))
  have hJ : LinearMap.ker J = ⊥ := by
    refine LinearMap.ker_eq_bot.mpr ?_
    intro x y h
    apply Finsupp.ext
    intro i
    apply sub_eq_zero.mp
    refine (Module.forall_dual_apply_eq_zero_iff k _).mp ?_
    intro e
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun (congrFun h e) i
  obtain ⟨T, hT⟩ := J.exists_leftInverse_of_injective hJ
  have hrank (f : V →ₗ[k] k) (a : A) :
      f.smulRight a ∈ (LinearMap.range J).comap Q := by
    refine ⟨Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton k A a) (q f), ?_⟩
    funext e
    apply Finsupp.ext
    intro i
    change e (q f i • a) = q (e.comp (f.smulRight a)) i
    have he : e.comp (f.smulRight a) = e a • f := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        map_smul, smul_eq_mul, mul_comm]
    rw [he, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  refine ⟨T.comp Q, ?_⟩
  intro r hr e i
  obtain ⟨x, hx⟩ : Q r ∈ LinearMap.range J :=
    finite_rank_mem ((LinearMap.range J).comap Q) hrank r hr
  have h : J (T (Q r)) = Q r := by
    rw [← hx, show T (J x) = x from LinearMap.congr_fun hT x]
  exact DFunLike.congr_fun (congrFun h e) i

/-- Choose one linear extension for all inputs. -/
def lift : (V →ₗ[k] A) →ₗ[k] (ι →₀ A) :=
  (exists_lift (A := A) q).choose

theorem lift_apply (r : V →ₗ[k] A) (hr : FiniteDimensional k (LinearMap.range r))
    (e : A →ₗ[k] k) (i : ι) :
    e (lift q r i) = q (e.comp r) i :=
  (exists_lift (A := A) q).choose_spec r hr e i

/-- Every coefficient belongs to the range of the finite-rank input. -/
theorem lift_mem (r : V →ₗ[k] A) (hr : FiniteDimensional k (LinearMap.range r))
    (i : ι) : lift q r i ∈ LinearMap.range r := by
  by_contra hn
  obtain ⟨e, hne, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have h : e.comp r = 0 := by
    apply LinearMap.ext
    intro v
    have hv : e (r v) ∈ Submodule.map e (LinearMap.range r) :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self r v)
    rw [he] at hv
    exact hv
  apply hne
  rw [lift_apply q r hr, h, map_zero]
  rfl

end PeriodFactor.VectorRead
