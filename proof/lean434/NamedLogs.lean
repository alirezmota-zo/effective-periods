import FiniteSource

/-! # Prime logarithms modulo the Tate algebra

A joint sum of Kummer comparisons carries every conjugate of the weight
operator. Its two relevant entries are the same for all Tate periods and
vary by the conjugated logarithm ratios for the logarithms. -/
noncomputable section
namespace NumericalBridge.FiniteSource
open PeriodFactor.Numbers PeriodFactor.FiniteMotion OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

private def L (j : Nat.Primes) : ℂ := (Real.log (j.val:ℝ) : ℂ)

private lemma expL (j : Nat.Primes) : IsAlgebraic ℚ (Complex.exp (L j)) := by
  rw [L, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast j.prop.pos), Complex.ofReal_natCast]
  exact isAlgebraic_nat _

private lemma realIndependent :
    LinearIndependent ℚ (fun j : Nat.Primes => Real.log (j.val:ℝ)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s n e j hj
  let a (l : Nat.Primes) := (n l).toNat
  let b (l : Nat.Primes) := (-n l).toNat
  let G (u : Nat.Primes → ℕ) := ∏ l ∈ s, l.val ^ u l
  have expSum (u : Nat.Primes → ℕ) :
      Real.exp (∑ l ∈ s, (u l : ℤ) • Real.log (l.val:ℝ)) = (G u : ℝ) := by
    rw [Real.exp_sum]
    unfold G
    push_cast
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [zsmul_eq_mul, Int.cast_natCast, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast l.prop.pos)]
  have h : G a = G b := by
    apply Nat.cast_injective (R := ℝ)
    rw [← expSum, ← expSum]
    congr 1
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl ?_).trans e
    intro l _
    rw [← sub_smul, show (a l : ℤ) - b l = n l by unfold a b; omega]
  have fac (u : Nat.Primes → ℕ) : (G u).factorization j.val = u j := by
    unfold G
    rw [Nat.factorization_prod (fun l _ => pow_ne_zero _ l.prop.ne_zero),
      Finsupp.finset_sum_apply, Finset.sum_eq_single_of_mem j hj,
      j.prop.factorization_pow, Finsupp.single_eq_same]
    intro l _ hne
    rw [l.prop.factorization_pow, Finsupp.single_eq_of_ne (mt Subtype.ext (Ne.symm hne))]
  have he : a j = b j := by rw [← fac a, h, fac b]
  unfold a b at he
  omega

private lemma ratioIndependent :
    LinearIndependent ℚ (fun j : Option Nat.Primes =>
      j.elim (1 : ℂ) (fun l => L l / (tau : ℂ))) := by
  have h : LinearIndependent ℚ (fun j : Option Nat.Primes => j.elim (tau:ℂ) L) := by
    apply linearIndependent_option.mpr
    change LinearIndependent ℚ L ∧ (tau:ℂ) ∉ Submodule.span ℚ (Set.range L)
    let m := Complex.ofRealAm.restrictScalars ℚ
    refine ⟨realIndependent.map' m.toLinearMap (LinearMap.ker_eq_bot.mpr
      (fun _ _ h => Complex.ofReal_injective h)), ?_⟩
    have hs : Submodule.span ℚ (Set.range L) ≤ LinearMap.range m.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      exact ⟨Real.log (l.val:ℝ),rfl⟩
    intro hmem
    obtain ⟨r,hr⟩ := hs hmem
    change (r : ℂ) = (tau : ℂ) at hr
    have hr0 : r = 0 := by simpa [coe_tau] using congrArg Complex.re hr
    apply tau_cne
    rw [← hr,hr0,Complex.ofReal_zero]
  let d := LinearMap.mulRight ℚ (tau : ℂ)⁻¹
  have hd : LinearMap.ker d = ⊥ := LinearMap.ker_eq_bot.mpr
    (fun _ _ h => mul_right_cancel₀ (inv_ne_zero tau_cne) h)
  convert h.map' d hd using 1
  funext j

  cases j with
  | none => exact (mul_inv_cancel₀ tau_cne).symm
  | some j => exact div_eq_mul_inv _ _

private def B (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  MixedOrbit.D w₂ * N₂ x

private def A (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,x / (tau:ℂ);0,2]

private lemma B_eq (x : ℂ) : B x = !![1, x; 0, (tau : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B,MixedOrbit.D,w₂,N₂,diagonal_mul]

private lemma A_mul (x : ℂ) :
    A x * B x = B x * diagonal (fun i => (2 : ℂ)^w₂ i) := by
  rw [B_eq]
  ext i j
  rw [mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [A, w₂, Matrix.mul_apply, Fin.sum_univ_succ, -coe_tau, div_mul_cancel₀ _ tau_cne] <;> ring

variable {p : RSys.Pred qbar HT} (H : FiniteSource p)
variable {J : Type} [Fintype J] [DecidableEq J]

private abbrev I (J : Type) := Σ _ : J, Fin 2

private def block (x : J → ℂ) : Matrix (I J) (I J) ℂ :=
  blockDiagonal' (m' := fun _ => Fin 2) (n' := fun _ => Fin 2) (fun j => B (x j))

private def act (x : J → ℂ) : Matrix (I J) (I J) ℂ :=
  blockDiagonal' (m' := fun _ => Fin 2) (n' := fun _ => Fin 2) (fun j => A (x j))

private lemma act_mul (x : J → ℂ) :
    act x * block x = block x * diagonal (fun i => (2 : ℂ)^w₂ i.2) := by
  unfold act block
  rw [← blockDiagonal'_mul]
  simp only [A_mul, blockDiagonal'_mul, blockDiagonal'_diagonal]

include H in
private lemma jointGeneric (x : J → ℂ) (h : ∀ j, IsAlgebraic ℚ (Complex.exp (x j)))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (f : MvPolynomial (I J × I J) k)
    (hf : MvPolynomial.aeval (flat (block x)) f = 0) :
    MvPolynomial.aeval (flat ((act x).map σ * block x)) f = 0 := by
  have ex : Nonempty (Graded p (fun i : I J => w₂ i.2) (block x)) := by
    unfold block B MixedOrbit.D
    rw [blockDiagonal'_mul,blockDiagonal'_diagonal]
    exact Graded.sums H.tensor (fun _ : J => Fin 2) (fun _ => w₂) (fun j => N₂ (x j))
      (fun j => H.selected.logs _ (h j))
  obtain ⟨D⟩ := ex
  have O : MatrixOrbit k (block x) D.X.group := by
    have hO := system_orbit D.X (H.comparison _ D.mem).generic
    rw [D.comparison] at hO
    exact hO
  let t := D.X.T (HodgeSpan.two,1)
  have ht : t.val = act x := by
    apply O.unit.mul_left_inj.mp
    exact (D.action HodgeSpan.two).trans (act_mul x).symm
  have hm : twist σ.toRingEquiv t ∈ D.X.group :=
    D.X.definedOver_group _ (.rat _) (D.X.T_mem_group _)
  rw [← ht]
  exact O.generic _ hm f hf

omit [Fintype J] in
private lemma block_entry (x : J → ℂ) (j : J) :
    block x ⟨j,0⟩ ⟨j,1⟩ = x j ∧ block x ⟨j,1⟩ ⟨j,1⟩ = (tau:ℂ) := by
  simp only [block,blockDiagonal'_apply_eq,B_eq]
  exact ⟨rfl,rfl⟩

private lemma act_entry (x : J → ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) (j : J) :
    ((act x).map σ * block x) ⟨j,0⟩ ⟨j,1⟩ = x j + σ (x j / (tau:ℂ)) * (tau:ℂ) ∧
    ((act x).map σ * block x) ⟨j,1⟩ ⟨j,1⟩ = 2 * (tau:ℂ) := by
  unfold act block
  rw [blockDiagonal'_map _ _ (map_zero _),← blockDiagonal'_mul]
  simp only [blockDiagonal'_apply_eq,B_eq]
  simp [A, Matrix.mul_apply, Fin.sum_univ_succ, map_ofNat]

open MvPolynomial in
include H in
private lemma unchanged (x : J → ℂ) (h : ∀ j, IsAlgebraic ℚ (Complex.exp (x j)))
    (c : J → k) (q : Polynomial k)
    (hq : Polynomial.aeval (tau:ℂ) q = ∑ j, (c j : ℂ) * x j)
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∑ j, (c j : ℂ) * σ (x j / (tau:ℂ)) = ∑ j, (c j : ℂ) * (x j / (tau:ℂ)) := by
  cases isEmpty_or_nonempty J with
  | inl hJ => simp
  | inr hJ =>
    let a := hJ.some
    let f : MvPolynomial (I J × I J) k :=
      Polynomial.aeval (X (⟨a,1⟩,⟨a,1⟩)) q - ∑ j, C (c j) * X (⟨j,0⟩,⟨j,1⟩)
    have val (M : Matrix (I J) (I J) ℂ) :
        aeval (flat M) f = Polynomial.aeval (M ⟨a,1⟩ ⟨a,1⟩) q -
          ∑ j, (c j : ℂ) * M ⟨j,0⟩ ⟨j,1⟩ := by
      simp only [f,map_sub,← Polynomial.aeval_algHom_apply,map_sum,map_mul,aeval_X,aeval_C]
      rfl
    have hf : aeval (flat (block x)) f = 0 := by
      rw [val,(block_entry _ _).2,hq]
      simp only [(block_entry x _).1,sub_self]
    have move (ρ : ℂ ≃ₐ[ℚ] ℂ) :
        Polynomial.aeval (2*(tau:ℂ)) q = ∑ j, (c j : ℂ) * x j +
          (∑ j, (c j : ℂ) * ρ (x j / (tau:ℂ))) * (tau:ℂ) := by
      have hm := H.jointGeneric x h ρ f hf
      rw [val,(act_entry _ _ _).2,sub_eq_zero] at hm
      rw [hm,Finset.sum_mul,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(act_entry _ _ _).1,mul_add,mul_assoc]
    exact mul_right_cancel₀ tau_cne (add_left_cancel ((move σ).symm.trans (move 1)))

include H in
theorem primeLogs :
    LinearIndependent k (fun l : Nat.Primes =>
      weightProjection {(tau:ℂ)} (raw true) 0 ((Real.log (l.val:ℝ)):ℂ)) := by
  apply linearIndependent_iff.mpr
  intro c hc
  have hb : (∑ j ∈ c.support, c j • L j) ∈ lowerWeights {(tau:ℂ)} (raw true) 0 := by
    apply (Submodule.Quotient.mk_eq_zero (lowerWeights {(tau:ℂ)} (raw true) 0).toSubmodule).mp
    change weightProjection {(tau:ℂ)} (raw true) 0 (∑ j ∈ c.support, c j • L j) = 0
    simp only [map_sum,map_smul]
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at hc
    exact hc
  simp only [lowerWeights,Nat.not_lt_zero,Set.iUnion_of_empty,Set.iUnion_empty,
    Set.union_empty] at hb
  obtain ⟨q,hq⟩ := Algebra.adjoin_mem_exists_aeval k (tau:ℂ) hb
  apply varying _ ratioIndependent c
  intro σ
  let J := ↥c.support
  let x : J → ℂ := fun j => L j.val
  have eq : Polynomial.aeval (tau:ℂ) q = ∑ j : J, (c j.val : ℂ) * x j := by
    rw [hq,← Finset.sum_attach]
    simp only [Algebra.smul_def]
    rfl
  rw [← Finset.sum_attach,← Finset.sum_attach c.support (fun j => (c j : ℂ) * (L j / (tau : ℂ)))]
  exact H.unchanged x (fun j => expL j.val) (fun j => c j.val) q eq σ

end NumericalBridge.FiniteSource
#print axioms NumericalBridge.FiniteSource.primeLogs
