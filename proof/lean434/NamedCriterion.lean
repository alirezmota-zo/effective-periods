import FiniteSource
import PeriodFactor.Principal
import PeriodFactor.Subfamily

/-!
# Adding an extra effective comparison to the numerical probes

A chosen finite comparison may be observed alongside all the scheduled
comparisons. Its specialized response therefore tests membership in the
same numerical algebra of lower weights.
-/
noncomputable section
namespace NumericalBridge.Selected
open PeriodFactor.Numbers Frame FrameTower Matrix Projectors PeriodFactor.Moving
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.Exponential
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {p : RSys.Pred qbar HT} (H : Selected p)

theorem schedule_extra (c : Cell) (hc : p c.X) (he : effective c.X) :
    ∃ D : Schedule H, c ∈ Set.range D.B := by
  obtain ⟨S⟩ := H.enumerate
  let B : ℕ → Cell := fun n => Nat.casesOn n c S.B
  have inc : Set.range S.B ⊆ Set.range B := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,rfl⟩
  have L : ListCells p B := by
    refine ⟨H.tensor,H.comparison,?_,?_,?_,?_⟩
    · rintro (_|n)
      · exact hc
      · exact S.list.mem n
    · rintro (_|n)
      · exact fun i j => he (i,j)
      · exact S.list.effective n
    · intro x
      obtain ⟨n,h⟩ := S.list.exhaust x
      exact ⟨n+1,h⟩
    · intro K _ _ t
      obtain ⟨n,h⟩ := S.list.types K t
      exact ⟨n+1,h⟩
  exact ⟨⟨B,L,inc S.two,inc S.linked,fun t => inc (S.rows t)⟩,0,rfl⟩

include H in
theorem observe_extra {ι : Type} [DecidableEq ι] [Fintype ι] {w : ι → ℕ}
    {B : Matrix ι ι ℂ} (D : Graded p w B) (he : ∀ i j, B i j ∈ P) :
    ∃ (I : Type) (A : Blocks I) (b : I) (T : I → Grading k P),
      (∀ i a, ((T i).H a).eval 2 = A.F i a) ∧
      MatrixPaths (T b) (fun i => (T i).H) ∧ Nonempty (Observed A b w B) := by
  obtain ⟨S,h⟩ := H.schedule_extra (H.toCell D) D.mem (of_entry D he)
  obtain ⟨r⟩ := (data S.R.L).solve
  obtain ⟨T,hf,_,M,_⟩ := (S.comparisons r).resolves
  exact ⟨_,_,_,T,hf,M,⟨((S.model D h).mark.install r).observe _⟩⟩

end NumericalBridge.Selected
end

/-! # The odd two-dimensional comparisons survive all lower weights -/
noncomputable section
namespace NumericalBridge.OddTest
open PeriodFactor.Numbers PeriodFactor.Moving Matrix ComplexConjugate
open EulerGap ReflectionPoint DenseEuler OddReflection
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {I ι : Type} [Fintype ι] [DecidableEq ι]
    {F : I → P →ₐ[k] P} {base : I}

/- These two auxiliary lemmas follow the private row argument in NamedReflection.
   Keeping the weight abstract lets one use it for any odd two-dimensional block. -/
private theorem nonzero_sample {q v : I → Matrix ι ι k} {g : Matrix ι ι ℂ}
    {weight : ι → ℕ} {o j : ι} (h : Covers g g q v)
    (hn : response weight g g o j ≠ 0) :
    ∃ i, response weight (q i) (v i) o j ≠ 0 := by
  by_contra! hh
  have hm := response_mem weight (fun _ : Unit => o) (fun _ => j) h
  have hz : (fun _ : Unit => response weight g g o j) ∈ (⊥ : Submodule ℂ (Unit → ℂ)) := by
    refine (Submodule.span_le.mpr ?_) hm
    rintro _ ⟨i,rfl⟩
    apply (Submodule.mem_bot ℂ).mpr
    funext u
    simp [hh i]
  exact hn (congrFun ((Submodule.mem_bot ℂ).mp hz) ())

private theorem from_row (T : I → Grading k P) (hf : ∀ i a, ((T i).H a).eval 2 = F i a)
    {r : ι → P} {q v : I → Matrix ι ι k} {g : Matrix ι ι ℂ} {weight : ι → ℕ}
    (hq : ∀ i, q i * v i = 1) (hv : ∀ i, v i * q i = 1)
    (bq : q base = 1) (bv : v base = 1)
    (hr : RowAction F r q v weight) (h : Covers g g q v)
    {o j : ι} (hz : weight o = 0) (ho : r o = 1) (hu : ∀ l, weight l = 0 → l = o)
    (hn : response weight g g o j ≠ 0) {s : ℕ} (he : s+1 = weight j) :
    Responds (T base) (fun i => (T i).H) s (r j) := by
  have B : BasedRow (T base) r weight o := by
    refine ⟨hz,ho,fun l hl ne => (ne (hu l hl)).elim,?_⟩
    intro l
    apply (T base).monomial_of_doubling (hf base)
    rw [hr base l,bq,bv,Matrix.one_mul,Matrix.mul_one]
    simp [diagonal_apply,ite_smul]
    rw [Algebra.smul_def,map_pow,map_ofNat]
  obtain ⟨i,hi⟩ := nonzero_sample h hn
  refine ⟨i,?_⟩
  rw [he,B.read (q i) (v i) (hf i) (hq i) (hv i) (hr i) j (he ▸ Nat.succ_pos s)]
  exact (map_ne_zero_iff (algebraMap k P) (algebraMap k P).injective).mpr hi

abbrev degree (n : ℕ) : Fin 2 → ℕ := ![0,2*n+3]

abbrev block (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,(oddValue n:ℂ);0,(tau:ℂ)^(2*n+3)]

theorem reflect (n : ℕ) :
    (block n)⁻¹ * (block n * S₂ * (block n)⁻¹).map conj * block n =
      g₂ (oddValue n : ℂ) := by
  have e : block n = period w₂ ((tau:ℂ)^(2*n+3)) (N₂ (oddValue n:ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block,period,w₂,N₂]
  rw [e]
  exact g₂_conjugate _ _ (pow_ne_zero _ tau_cne) (odd_imag n) (odd_real n)

theorem response_ne (n : ℕ) :
    response (degree n) (g₂ (oddValue n : ℂ)) (g₂ (oddValue n : ℂ)) 0 1 ≠ 0 := by
  have eq : response (degree n) (g₂ (oddValue n : ℂ)) (g₂ (oddValue n : ℂ)) 0 1 =
      -(4*(oddValue n : ℂ)) * ((2*n+3:ℕ) : ℂ) := by
    rw [g₂_eq]
    simp only [response,euler,degree,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply,
      Matrix.sub_apply]
    simp
  rw [eq]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (odd_ne_zero n)))
    (Nat.cast_ne_zero.mpr (by omega))

theorem detected {A : Blocks I} (n : ℕ) (D : Observed A base (degree n) (block n))
    (T : I → Grading k P) (hf : ∀ i a, ((T i).H a).eval 2 = A.F i a) :
    Responds (T base) (fun i => (T i).H) (2*n+2) (oddValue n) := by
  have hs : HasSign (block n) D.X.group S₂ := by
    apply D.sign
    unfold S₂
    congr 1
    funext i
    have h : Odd (2*n+3) := ⟨n+1, by omega⟩
    fin_cases i <;> simp [degree,h.neg_one_pow]
  have u : ∀ l, degree n l = 0 → l = 0 := by
    intro l
    fin_cases l <;> simp [degree]
  have hr : RowAction A.F ![1,oddValue n] D.q D.v (degree n) := by
    apply D.row 0
    intro b
    fin_cases b <;> simp [block]
  have hc := covers D.orbit (reflected D.orbit.unit D.stable hs (reflect n))
    (involution₂ _) D.vq D.lift
  exact from_row T hf D.qv D.vq D.qb D.vb hr hc rfl rfl u (response_ne n) (s := 2*n+2) rfl

theorem outside {p : RSys.Pred qbar HT} (H : Selected p) (n : ℕ)
    (D : Graded p (degree n) (block n))
    (h : (oddValue n:ℂ) ∈ raw true (2*n+2)) :
    (oddValue n:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw true) (2*n+2) := by
  have he : ∀ i j, block n i j ∈ P := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [block]
    all_goals exact P.pow_mem tau.property _
  obtain ⟨I,A,b,T,hf,M,⟨E⟩⟩ := H.observe_extra D he
  exact ((M.probes true).responds_iff (Submodule.subset_span h)).mp (detected n E T hf)

end NumericalBridge.OddTest
end

/-! # All named values as a single polynomial factor of the effective period ring -/
noncomputable section
namespace NumericalBridge.Simultaneous
open PeriodFactor PeriodFactor.Numbers MvPolynomial
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000

/-- The two series of names, with one more index for the depth-two value. -/
abbrev Index := Nat.Primes ⊕ Option ℕ

def logComplex (l : Nat.Primes) : ℂ := (Real.log (l.val : ℝ) : ℂ)

theorem raw_log (l : Nat.Primes) : logComplex l ∈ raw true 0 := by
  refine Or.inl ⟨rfl,?_⟩
  have hl : 0 < (l.val:ℝ) := by exact_mod_cast l.property.pos
  rw [logComplex,← Complex.ofReal_exp,Real.exp_log hl,Complex.ofReal_natCast]
  simpa using (isAlgebraic_rat ℚ (A := ℂ) (l.val:ℚ))

def value : Index → P
  | .inl l => ⟨logComplex l,raw_le true 0 (raw_log l)⟩
  | .inr none => zeta35
  | .inr (some n) => oddValue n

def stage : Index → ℕ
  | .inl _ => 0
  | .inr none => 7
  | .inr (some n) => 2*n+2

abbrev proj (s : ℕ) := weightProjection {(tau:ℂ)} (raw true) s
abbrev earlier (s : ℕ) := lowerWeights {(tau:ℂ)} (raw true) s

def seeds (s : ℕ) : Set ℂ :=
  if s = 0 then Set.range logComplex
  else if s = 7 then {(zeta35:ℂ)}
  else if s % 2 = 0 then {(oddValue ((s-2)/2):ℂ)}
  else ∅

theorem in_seeds (i : Index) : (value i:ℂ) ∈ seeds (stage i) := by
  rcases i with l|(_|n)
  · exact (show logComplex l ∈ seeds 0 by simp [seeds])
  · simp [value,stage,seeds]
  · have h : 2*n+2 ≠ 7 := by omega
    have h' : (2*n+2)%2=0 := by omega
    have h'' : (2*n+2-2)/2=n := by omega
    simp only [value,stage,seeds,if_neg (show 2*n+2 ≠ 0 by omega),if_neg h,if_pos h',
      h'',Set.mem_singleton_iff]

theorem seeds_sub (oddRaw : ∀ n, (oddValue n:ℂ) ∈ raw true (2*n+2)) (s : ℕ) :
    seeds s ⊆ raw true s := by
  unfold seeds
  split_ifs with h e r
  · subst s
    rintro _ ⟨l,rfl⟩
    exact raw_log l
  · subst s
    exact Set.singleton_subset_iff.mpr (raw_sub false _ raw_zeta35)
  · have eq : 2*((s-2)/2)+2=s := by omega
    have hz := oddRaw ((s-2)/2)
    rw [eq] at hz
    exact Set.singleton_subset_iff.mpr hz
  · exact Set.empty_subset _

abbrev LogsIndependent := LinearIndependent k (proj 0 ∘ logComplex)

theorem logs_injective (L : LogsIndependent) : Function.Injective logComplex :=
  fun _ _ e => L.injective (congrArg (proj 0) e)

theorem seeds_indep (L : LogsIndependent)
    (Z : ∀ n, (oddValue n:ℂ) ∉ earlier (2*n+2))
    (D : (zeta35:ℂ) ∉ earlier 7) (s : ℕ) :
    LinearIndepOn k (proj s) (seeds s) := by
  have singleton {a : ℂ} (h : a ∉ earlier s) :
      LinearIndepOn k (proj s) {a} :=
    .singleton fun e => h ((Submodule.Quotient.mk_eq_zero _).mp e)
  unfold seeds
  split_ifs with h e r
  · subst s
    exact (linearIndepOn_range_iff (logs_injective L) _).mpr L
  · subst s
    exact singleton D
  · have eq : 2*((s-2)/2)+2=s := by omega
    apply singleton
    have hz := Z ((s-2)/2)
    rw [eq] at hz
    exact hz
  · exact linearIndepOn_empty _ _

/-- The chosen representatives carry distinct indices even before obtaining
their algebraic independence. -/
theorem embed (L : LogsIndependent) {D : RawChoice true}
    (hD : ∀ n, seeds n ⊆ D.B n) :
    ∃ e : Index ↪ D.Ix, D.picks (raw_le true) ∘ e = value := by
  let f (i : Index) : D.Ix := ⟨stage i,value i,hD _ (in_seeds i)⟩
  have hi : Function.Injective f := by
    intro a b e
    have g : stage a = stage b := congrArg Sigma.fst e
    have z : (value a:ℂ) = (value b:ℂ) := congrArg (fun x : D.Ix => x.2.val) e
    rcases a with l|(_|n) <;> rcases b with m|(_|r) <;> simp only [stage] at g
    · rw [logs_injective L (show logComplex l = logComplex m from z)]
    all_goals first | rfl | omega | rw [show n = r by omega]
  exact ⟨⟨f,hi⟩,rfl⟩

/-- An evaluation isomorphism, including the specified constants, together with
injectivity over k, extension-contraction, primeness and extension of prime ideals. -/
def Statement : Prop :=
  (∃ R : Subalgebra k P, tau ∈ R ∧
    ∃ e : MvPolynomial Index R ≃ₐ[k] P,
      (∀ r : R, e (C r) = (r:P)) ∧ ∀ i, e (X i) = value i) ∧
    Conclusions k value tau

theorem assemble (H : HasFiniteSource) (L : LogsIndependent)
    (oddRaw : ∀ n, (oddValue n:ℂ) ∈ raw true (2*n+2))
    (Z : ∀ n, (oddValue n:ℂ) ∉ earlier (2*n+2)) : Statement := by
  obtain ⟨I,A,⟨N⟩⟩ := comparisons_of_finite_source H
  obtain ⟨T,_,_,M,R⟩ := N.resolves
  have h8 := ((M.probes true).responds_iff
    (Submodule.subset_span (raw_sub false _ raw_zeta35))).mp R.double
  obtain ⟨D,hD⟩ := Selection.with_seeds seeds (seeds_sub oddRaw) (seeds_indep L Z h8)
  obtain ⟨Q,hQ⟩ := (M.probes true).coordinates D
  obtain ⟨e,he⟩ := embed L hD
  have hv : Q.y ∘ e = value := by rw [hQ,he]
  let U := Q.T.subfamily e
  have hf := fun c : k => Q.T.subfamily_fixed e (Q.fixed c)
  have ht := Q.T.subfamily_fixed e Q.fixed_tau
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  unfold Statement
  rw [← hv]
  exact ⟨⟨U.coeffs hf,U.mem_base_of_fixed ht,U.algSplit hf,U.decode_C,U.algSplit_X hf⟩,
    principal U hf ht⟩

end NumericalBridge.Simultaneous
end
