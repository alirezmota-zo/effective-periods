import PeriodFactor.MiddleShift

/-!
# Appending a translated ratio to a finite tuple

A ratio need only belong to the ambient subalgebra. Clearing a single
pivot in the polynomial identity works simultaneously before and after
the motion. The extended tuple does not contain the inverse pivot.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial Matrix

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]

def withRatio (b : ι → K) (x : K) : ι ⊕ Fin 2 → K := Sum.elim b ![x,1]

theorem withRatio_clear (u v : ι) (p : MvPolynomial (ι ⊕ Fin 2) k) :
    ∃ (q : MvPolynomial ι k) (n : ℕ), ∀ (b : ι → K) (x : K), b u = b v * x →
      aeval b q = b v ^ n * aeval (withRatio b x) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c,0,fun b x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨f,m,hf⟩ := hp
    obtain ⟨g,n,hg⟩ := hq
    refine ⟨X v ^ n * f + X v ^ m * g,m+n,fun b x h => ?_⟩
    rw [map_add,map_mul,map_pow,aeval_X,hf b x h,map_mul,map_pow,aeval_X,hg b x h,
      map_add,pow_add]
    ring
  | mul_X p l hp =>
    obtain ⟨f,m,hf⟩ := hp
    rcases l with l | l
    · refine ⟨f * X l,m,fun b x h => ?_⟩
      rw [map_mul,hf b x h,aeval_X,map_mul,aeval_X,mul_assoc]
      rfl
    fin_cases l
    · refine ⟨f * X u,m+1,fun b x h => ?_⟩
      rw [map_mul,hf b x h,aeval_X,map_mul,aeval_X,h,pow_succ]
      change _ = _ * (_ * x)
      ring
    · refine ⟨f,m,fun b x h => ?_⟩
      rw [hf b x h,map_mul,aeval_X]
      change _ = _ * (_ * (1:K))
      rw [mul_one]

variable [Fintype ι] [DecidableEq ι]

theorem withRatio_shift {b : ι → K} {x : K} {L : Matrix ι ι k} {d : k} {u v : ι}
    (hu : IsUnit L) (hL : Preserves b L) (hd : d ≠ 0) (hv : b v ≠ 0)
    (hx : b u = b v * x) (h0 : move b L v = b v)
    (h1 : move b L u = b u + b v * algebraMap k K d) :
    Shift k (withRatio b x) x := by
  let N : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) k := fromBlocks L 0 0 !![1,0;d,1]
  have hN : IsUnit N := by
    apply N.isUnit_iff_isUnit_det.mpr
    dsimp only [N]
    rw [det_fromBlocks_zero₂₁,det_fin_two]
    simpa using L.isUnit_iff_isUnit_det.mp hu
  have e : move (withRatio b x) N = withRatio (move b L) (x + algebraMap k K d) := by
    funext a
    rcases a with a | a
    · simp [move,withRatio,N,Fintype.sum_sum_type]
    fin_cases a <;> simp [move,withRatio,N,Fintype.sum_sum_type,Fin.sum_univ_two]
  refine ⟨N,X (.inr 0),d,hN,?_,aeval_X _ _,hd,?_⟩
  · intro p hp
    obtain ⟨q,n,hq⟩ := withRatio_clear (K := K) u v p
    have he := hL q (by rw [hq b x hx,hp,mul_zero])
    have e' : move b L u = move b L v * (x + algebraMap k K d) := by
      rw [h1,h0,hx,mul_add]
    rw [hq _ _ e',h0] at he
    rw [e]
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero n hv)
  · rw [e,aeval_X]; rfl

/-- From one finite comparison, build the witness needed for the three given
elements. The normalized middle entry lives in the ambient subalgebra and is
not required to be a polynomial in the finite comparison entries. -/
theorem middle_windows {k K : Type*} {ι : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K} {i m j : ι}
    {A : Subalgebra k K} {x a b c : A}
    (hu : IsUnit B) (O : Ternary k B) (h : ThreeRows B i m j) (him : i ≠ m)
    (hx : B m i = B m m * (x : K))
    (σ : K ≃ₐ[k] K) (hi : σ (B i i) = B i i) (hm : σ (B m m) = B m m)
    (hne : σ (B m i) ≠ B m i) (eff : ∀ l, flat B l ∈ A)
    (ha : (a : K) ∈ Algebra.adjoin k (Set.range (flat B)))
    (hb : (b : K) ∈ Algebra.adjoin k (Set.range (flat B)))
    (hc : (c : K) ∈ Algebra.adjoin k (Set.range (flat B))) :
    ∃ (ρ : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (v : ρ → A),
      a ∈ Algebra.adjoin k (Set.range v) ∧ b ∈ Algebra.adjoin k (Set.range v) ∧
      c ∈ Algebra.adjoin k (Set.range v) ∧ Shift k v x := by
  obtain ⟨L,d,hL,hp,hd,e1,e2⟩ := middle_motion hu O h him σ hi hm hne
  let v := withRatio (flat B) (x : K)
  have s : Shift k v (x : K) :=
    withRatio_shift (u := (m,i)) (v := (m,m)) hL hp hd (h.pivots hu him).2 hx e1 e2
  have hv : ∀ l, v l ∈ A := by
    rintro (l | l)
    · exact eff l
    fin_cases l
    · exact x.property
    · exact A.one_mem
  have hl : Algebra.adjoin k (Set.range (flat B)) ≤ Algebra.adjoin k (Set.range v) := by
    apply Algebra.adjoin_mono
    rintro _ ⟨l,rfl⟩
    exact ⟨.inl l,rfl⟩
  exact ⟨(ι × ι) ⊕ Fin 2,inferInstance,inferInstance,liftTuple A v hv,lift_mem hv (hl ha),
    lift_mem hv (hl hb),lift_mem hv (hl hc),lift_shift hv s⟩

end PeriodFactor.FiniteMotion
