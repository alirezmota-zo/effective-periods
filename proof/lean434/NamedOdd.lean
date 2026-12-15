import FiniteSource
import OddMembers

/-!
# Odd zeta coordinates at every positive odd weight greater than one

We read the two coordinates indexed by the empty word and x^d y from
the numerical binary path. The depth-one column calculation adapts
Curves/Integrals/LiStep.lean at the unit root to the numerical shuffle series.
The signed projection commutes with the comparison matrices on the nose.
-/
noncomputable section
namespace NumericalBridge.FiniteSource
open PeriodFactor.Numbers Matrix
open OAI.NumberTheory.Transcendence
open Curves Curves.Series Groups MixedTate
open Depth.Ordinary Depth.KZBridge
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4000
variable {p : RSys.Pred qbar HT}

private lemma z_raw (d : ℕ) (hd : 0 < d) (big : Bool) :
    riemannZeta ((d+1:ℕ):ℂ) ∈ raw big d := by
  have hs : Hoffman.Admissible [d+1] := by simp [Hoffman.Admissible]; omega
  have h := raw_admissible hs (by simp) big
  have he : PeriodFactor.Harmonic.Adm [d+1] := by simp [PeriodFactor.Harmonic.Adm]; omega
  have ez : PeriodFactor.Harmonic.Z [d+1] = Hoffman.mzv [d+1] :=
    PeriodFactor.Harmonic.Z_strictZ he
  rw [← ez,PeriodFactor.Harmonic.Z_single (by omega)] at h
  simpa using h

theorem oddRaw (n : ℕ) : (oddValue n : ℂ) ∈ raw true (2*n+2) :=
  z_raw (2*n+2) (by omega) true

theorem oddRawSmall (n : ℕ) : (oddValue n : ℂ) ∈ raw false (2*n+2) :=
  z_raw (2*n+2) (by omega) false

private lemma drop_pure {f g : Words ℂ Bool} (hg : aug g = 0)
    (hf : ∀ k, f (List.replicate k false) = if k = 0 then 1 else 0)
    (d : ℕ) :
    (f * g) (List.replicate d false ++ [true]) =
      g (List.replicate d false ++ [true]) := by
  rw [Series.mul_apply _ _ (by trivial), sum_splits]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · have h : f [] = 1 := hf 0
    simp [h]
  · intro k hk hk'
    simp at hk
    by_cases hkd : k ≤ d
    · rw [List.take_append_of_le_length (by simpa), List.take_replicate,
        hf, min_eq_left hkd, if_neg hk', zero_mul]
    · rw [List.drop_eq_nil_of_le (by simpa using (show d+1 ≤ k by omega)),
        ← aug_apply, hg, mul_zero]

private lemma pure_x (k : ℕ) :
    numerical (List.replicate k false) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => exact numerical_shuffle.nil
  | succ k => exact numericalData.seed.pure k

private lemma aug_prod (l : List Bool) :
    aug (l.map (gen numerical)).prod = if l = [] then 1 else 0 := by
  cases l <;> simp [aug_gen]

private lemma prod_depth (l : List Bool) (d : ℕ) :
    (l.map (gen numerical)).prod (List.replicate d false ++ [true]) =
      if l = List.replicate d false ++ [true] then 1 else 0 := by
  induction l generalizing d with
  | nil => simp [Series.one_apply]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    cases a
    · rw [gen]
      cases d with
      | zero =>
        rw [List.replicate_zero, List.nil_append, X_mul_apply_cons _ _ _ (by trivial)]
        simp
      | succ d =>
        rw [List.replicate_succ, List.cons_append, X_mul_apply_cons _ _ _ (by trivial), ih]
        simp
    · have hp (k) : antipode numerical (List.replicate k false) = if k = 0 then 1 else 0 := by
        rw [antipode_apply, List.reverse_replicate, pure_x]
        split <;> simp_all only [List.length_replicate, pow_zero, mul_one, mul_zero]
      rw [gen, mul_assoc, mul_assoc, drop_pure (by simp) hp]
      cases d with
      | zero =>
        rw [List.replicate_zero, List.nil_append, X_mul_apply_cons _ _ _ (by trivial),
          ← aug_apply, map_mul, numerical_shuffle.aug, one_mul, aug_prod]
        simp
      | succ d =>
        rw [List.replicate_succ, List.cons_append, X_mul_apply_cons _ _ _ (by trivial)]
        simp

private lemma column_depth {l : List Bool} (hl : l ≠ []) (d : ℕ) :
    column numerical l (List.replicate d false ++ [true]) =
      if l = List.replicate d false ++ [true] then 1 else 0 := by
  rw [column, drop_pure (by rw [aug_prod, if_neg hl]) pure_x, prod_depth]


private lemma signed_projection {ι : Type} [DecidableEq ι] [Fintype ι]
    (cl : p.TensorClosed) (Y : TMatrix ι) (hy : p Y.toSys)
    (d : ℕ) (j o : ι) (hj : Y.deg j = (d:ℤ)+1) (ho : Y.deg o = 0)
    (ht : ∀ s, s ≠ o → Y.P.val j s = if j = s then tatePeriod^(d+1) else 0)
    (hb : ∀ s, s ≠ o → Y.P.val o s = 0) :
    p (TMatrix.step d (-Y.P.val j o)).toSys := by
  have hjo : j ≠ o := fun e => by rw [e,ho] at hj; omega
  let a : Fin 2 → ι := ![j,o]
  let sign : Fin 2 → ℂ := ![-1,1]
  let M : Matrix (Fin 2) ι ℂ := .of fun r s => if a r = s then sign r else 0
  let T := TMatrix.step d (-Y.P.val j o)
  have hr : IsRationalPoint ℚ M := by
    apply isRationalPoint_matrix_iff.mpr
    intro r s σ _
    change σ (M r s) = M r s
    fin_cases r <;> simp [M,sign,apply_ite σ]
  have hd : ShiftHomog T.deg Y.deg 0 M := by
    intro r s e
    rw [show M r s = if a r = s then sign r else 0 from rfl,if_neg]
    rintro rfl
    apply e
    fin_cases r <;> simp [T,TMatrix.step_deg,a,hj,ho]
  have he : T.P.val * M = M * Y.P.val := by
    ext r s
    have hrow : (M * Y.P.val) r s = sign r * Y.P.val (a r) s := by
      simp [M,Matrix.mul_apply,ite_mul]
    rw [hrow]
    by_cases hs : s = o
    · subst s
      have heo : Y.P.val o o = 1 := by
        rw [Y.triangular o o le_rfl,if_pos rfl,ho,zpow_zero]
      fin_cases r <;> simp [T,TMatrix.step_P,Matrix.mul_apply,Fin.sum_univ_succ,M,a,sign,hjo,heo]
    · fin_cases r <;>
        simp [T,TMatrix.step_P,Matrix.mul_apply,Fin.sum_univ_succ,M,a,sign,Ne.symm hs,hb s hs,ht s hs]
  have hs : Function.Surjective M.mulVec := by
    intro v
    refine ⟨fun s => if s = j then -v 0 else v 1,?_⟩
    funext r
    have hrow (u : ι → ℂ) : (M *ᵥ u) r = sign r * u (a r) := by
      simp [M,Matrix.mulVec,dotProduct,ite_mul]
    rw [hrow]
    fin_cases r <;> simp [a,sign,Ne.symm hjo]
  apply cl.subquotient hy
  refine ⟨.of ι,Y.toSys,1,M,?_,by intro x y e; simpa using e,
    TMatrix.isHom_of_period M hr hd he,hs⟩
  refine ⟨isRationalPoint_one,?_,fun _ => by simp⟩
  rw [RSys.dR,Matrix.mul_one,Units.mul_inv]
  exact isRationalPoint_one

/-- Every convergent depth-one period is a quotient of the corresponding
numerical binary path, with both Betti and de Rham maps given by the
same signed coordinate selection. -/
theorem zeta_step (H : FiniteSource p) (d : ℕ) (hd : 0 < d) :
    p (TMatrix.step d (riemannZeta ((d+1:ℕ):ℂ))).toSys := by
  let j : Curves.Word Bool (d+1) := ⟨List.replicate d false ++ [true],by simp⟩
  let o : Curves.Word Bool (d+1) := ⟨[],Nat.zero_le _⟩
  have hj : (adapted (d+1)).deg j = (d:ℤ)+1 := by
    change (j.val.length:ℤ) = _
    simp [j]
  have hz : -(adapted (d+1)).P.val j o = riemannZeta ((d+1:ℕ):ℂ) := by
    rw [adapted_entry]
    change -(tatePeriod ^ ([] : List Bool).length * column numerical []
      (List.replicate d false ++ [true])) = _
    rw [column,List.map_nil,List.prod_nil,mul_one,List.length_nil,pow_zero,one_mul,
      numerical_realizes.axis d hd, neg_neg,PeriodFactor.Harmonic.Z_single (by omega)]
  rw [← hz]
  apply signed_projection H.tensor _ ((represented_iff H.tensor _).mp (H.path d)) d j o hj rfl
  · intro s hs
    have hne : s.val ≠ [] := fun h => hs (BWord.ext h)
    rw [adapted_entry]
    change tatePeriod ^ s.val.length * column numerical s.val
      (List.replicate d false ++ [true]) = _
    rw [column_depth hne]
    by_cases e : j = s
    · subst s
      simp [j]
    · have e' : s.val ≠ List.replicate d false ++ [true] := fun h => e (BWord.ext h.symm)
      rw [if_neg e',mul_zero,if_neg e]
  intro s hs
  rw [(adapted (d+1)).triangular o s (by
    change (([] : List Bool).length : ℤ) ≤ (s.val.length : ℤ)
    simp),if_neg (Ne.symm hs)]

theorem oddFrame (H : FiniteSource p) (n : ℕ) :
    Nonempty (Graded p ![0,2*n+3] !![(1:ℂ),(oddValue n:ℂ);0,(tau:ℂ)^(2*n+3)]) := by
  have h : p (TMatrix.step (2*n+2) (oddValue n:ℂ)).toSys :=
    H.zeta_step (2*n+2) (by omega)
  let Y := Graded.dual H.tensor _ h ![2*n+3,0] (by
    intro i; fin_cases i <;> simp [TMatrix.step_deg]; omega)
  refine ⟨Y.reversed H.tensor _ _ (by intro i; fin_cases i <;> rfl) ?_⟩
  intro i j
  rw [TMatrix.step_P]
  fin_cases i <;> fin_cases j <;> rfl

end NumericalBridge.FiniteSource
#print axioms NumericalBridge.FiniteSource.zeta_step
#print axioms NumericalBridge.FiniteSource.oddRaw
#print axioms NumericalBridge.FiniteSource.oddRawSmall
#print axioms NumericalBridge.FiniteSource.oddFrame
