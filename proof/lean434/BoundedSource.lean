import PeriodFactor.NumericalTower
import FiniteSource
/-! # A contracting total-weight curve for an effective Hodge system -/
noncomputable section
namespace NumericalBridge.Bounds
open PeriodFactor PeriodFactor.Numbers PeriodFactor.FiniteMotion
open OAI.NumberTheory.Transcendence.Groups
open Matrix DirectSum
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {n : Type} [DecidableEq n] [Fintype n]

/-- Effectivity on the first index implies effectivity on the second
by conjugation, including the strictly lower terms of the Deligne splitting. -/
theorem indices (M : MHS n) (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1)
    (i : ℤ × ℤ) (hi : M.piece i ≠ ⊥) : 0 ≤ i.1 ∧ 0 ≤ i.2 := by
  refine ⟨he i hi,?_⟩
  by_contra! h
  have empty (j : ℤ × ℤ) (hj : j.1 < 0) : M.piece j ≤ ⊥ := by
    by_contra hn
    exact (he j (fun eq => hn eq.le)).not_gt hj
  have hs : conjSub (M.piece i) ≤ ⊥ :=
    (M.conjSub_piece_le i.2 i.1).trans (sup_le (empty _ h)
      (part_le fun j hj => empty j (hj.1.trans h)))
  exact hi (by simpa using congrArg conjSub (eq_bot_iff.mpr hs))

private def stabilizer (W : Submodule ℂ (n → ℂ)) : Subgroup (GL n ℂ) where
  carrier := {g | ∀ v ∈ W, g.val *ᵥ v = v}
  one_mem' _ _ := one_mulVec _
  mul_mem' {g h} hg hh v hv := by
    rw [Units.val_mul,← mulVec_mulVec,hh v hv,hg v hv]
  inv_mem' {g} hg v hv := by
    have e := congrArg (fun v => (g⁻¹).val *ᵥ v) (hg v hv)
    rw [mulVec_mulVec, Units.inv_mul,one_mulVec] at e
    exact e.symm

private theorem stabilizer_closed (W : Submodule ℂ (n → ℂ)) :
    ZClosed (stabilizer W : Set (GL n ℂ)) := by
  let C := Preaffine.coords (GL n ℂ)
  let _ := zariski (GL n ℂ)
  apply isClosed_of_closure_subset
  intro g hg v hv
  funext i
  let f (u : GL n ℂ) := (u.val *ᵥ v) i - v i
  have hf : f ∈ C := by
    have e : f = (∑ j, v j • (fun u : GL n ℂ => u.val i j)) -
        algebraMap ℂ (GL n ℂ → ℂ) (v i) := by
      funext u
      simp [f,mulVec,dotProduct,Finset.sum_apply,mul_comm]
    rw [e]
    apply C.sub_mem _ (C.algebraMap_mem _)
    refine C.sum_mem fun j _ => C.smul_mem ?_ _
    unfold C
    rw [coords_eq]
    exact Algebra.subset_adjoin ⟨(false,i,j),rfl⟩
  apply sub_eq_zero.mp
  apply (NumericalBridge.mem_closure.mp hg) ⟨f,hf⟩
  intro u hu
  exact sub_eq_zero.mpr (congrFun (hu v hv) i)

private theorem stabilizer_rat (M : MHS n) :
    DefinedOver ℚ (stabilizer (M.W 0) : Set (GL n ℂ)) := by
  intro σ _ u hu v hv
  have e := congrArg (twist σ) (hu _ (M.defined_W 0 σ.symm (.rat _) hv))
  rw [twist_matrix_mulVec,twist_twist_symm] at e
  exact e

/-- The entire rational Mumford--Tate group fixes W₀ pointwise. -/
theorem fixes_zero (M : MHS n) (he : ∀ i, M.piece i ≠ ⊥ → 0 ≤ i.1) :
    M.mt ≤ stabilizer (M.W 0) := by
  apply M.mt_minimal (stabilizer_closed _) (stabilizer_rat M)
  intro t v hv
  rw [M.opposed.W_eq_part] at hv
  refine part_induction (motive := fun v => (M.action t).val *ᵥ v = v) hv ?_
    (mulVec_zero _) (fun a b ha hb => by rw [mulVec_add,ha,hb])
  intro i hi x hx
  change x ∈ M.piece i at hx
  by_cases h : M.piece i = ⊥
  · rw [h,Submodule.mem_bot] at hx
    rw [hx,mulVec_zero]
  obtain ⟨hp,hq⟩ := indices M he i h
  have e : i = (0,0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
  have eq := mem_hodgeSpace.mp (M.action_spec i hx) t
  simpa [e,hodgeChar_apply] using eq


open Module
/-- Diagonalize the diagonal cocharacter on an eigenbasis selected from the
Deligne pieces. Only total weight zero can contribute a constant column. -/
theorem total_curve (X : HSys n) (H : Arch.Stage X) :
    ∃ W : Matrix n n (Polynomial ℂ), TotalWeight X.group W ∧
      ∀ t : ℂˣ, matAt W (t : ℂ) = (X.T (t,t)).val := by
  classical
  obtain ⟨M,hM⟩ := H.mhs
  have he := H.piece hM
  let I := Σ i : ℤ × ℤ, M.piece i
  let v : I → (n → ℂ) := fun i => i.2.val
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℂ v
  have span : ⊤ ≤ Submodule.span ℂ (Set.range (v ∘ a)) := by
    rw [hs,← M.iSup_piece]
    refine iSup_le fun i x hx => Submodule.subset_span ?_
    exact ⟨⟨i,x,hx⟩,rfl⟩
  let b := Basis.mk hi span
  let _ : Finite κ := Module.Finite.finite_basis b
  let _ : Fintype κ := Fintype.ofFinite _
  let e : κ ≃ n := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (finrank_pi ℂ))
  let B := b.reindex e
  let s := Pi.basisFun ℂ n
  let L := s.toMatrix B
  let R := B.toMatrix s
  let r : n → I := fun j => a (e.symm j)
  let w := fun j => ((r j).1.1 + (r j).1.2).toNat
  have hLR : L * R = 1 := s.toMatrix_mul_toMatrix_flip B
  have hv (i j) : L i j = v (r j) i := by
    simp [L,s,B,b,Basis.toMatrix_apply,r]
  have hw (j) : (r j).1.1 + (r j).1.2 = (w j : ℤ) := by
    have hne : M.piece (r j).1 ≠ ⊥ := by
      intro hh
      have hm : v (r j) ∈ M.piece (r j).1 := (r j).2.property
      rw [hh,Submodule.mem_bot] at hm
      exact hi.ne_zero (e.symm j) hm
    obtain ⟨hp,hq⟩ := indices M he _ hne
    exact (Int.toNat_of_nonneg (add_nonneg hp hq)).symm
  have hm (t : ℂˣ) : (X.T (t,t)).val = L * diagonal (fun j => (t:ℂ)^w j) * R := by
    have ht : (X.T (t,t)).val * L = L * diagonal (fun j => (t:ℂ)^w j) := by
      refine Matrix.ext fun i j => ?_
      have h := mem_hodgeSpace.mp (M.action_spec (r j).1 (r j).2.property) (t,t)
      rw [hodgeChar_apply,← zpow_add₀ (Units.ne_zero _),hw,zpow_natCast] at h
      rw [show X.T (t,t) = M.action (t,t) from hM.act _,Matrix.mul_diagonal,Matrix.mul_apply]
      simp only [hv]
      have hmi := congrFun h i
      rw [Pi.smul_apply,smul_eq_mul,mul_comm] at hmi
      exact hmi
    rw [← ht,Matrix.mul_assoc,hLR,Matrix.mul_one]
  refine ⟨totalMatrix L R w,totalWeight_of_columns hLR ?_ ?_,?_⟩
  · intro t ht
    exact ⟨_,X.T_mem_group _,hm (Units.mk0 t ht)⟩
  · intro g hg j hj i
    rw [H.group_eq,hM.mt_eq] at hg
    have hj' : v (r j) ∈ M.W 0 := by
      rw [M.opposed.W_eq_part]
      exact le_part M.piece (r j).1 (by rw [hw,hj]; simp) (r j).2.property
    have h : g.val *ᵥ v (r j) = v (r j) := fixes_zero M he hg _ hj'
    rw [Matrix.mul_apply]
    simp only [hv]
    exact congrFun h i
  · intro t
    rw [totalMatrix_eval,hm]

end NumericalBridge.Bounds
/-! # Total weight respects the joint inverse-comparison locus.
The projection of a group element is recovered from the generic inverse
matrix. No eigenbasis compatibility is needed. -/
namespace NumericalBridge.Bounds
open PeriodFactor PeriodFactor.Numbers PeriodFactor.FiniteMotion
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : HSys n} {Y : HSys m}

omit [DecidableEq n] [DecidableEq m] in
private theorem cut_mul (e : n ↪ m) (A B : Matrix m m ℂ)
    (h : ∀ i ∉ Set.range e, ∀ j, B i (e j) = 0) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective e e.injective (fun a => A (e i) (e a) * B (e a) (e j))
    (fun b => A (e i) b * B b (e j)) ?_ (fun _ => rfl)
  intro l hl
  simp only [h l hl j,mul_zero]

/-- Restriction of an inverse comparison point to a summand. -/
theorem cut_group (hx : X.Generic) (hy : Y.Generic)
    (e : n ↪ m) (hb : (Y.P⁻¹).val.submatrix e e = (X.P⁻¹).val)
    (ho : ∀ i ∉ Set.range e, ∀ j, (Y.P⁻¹).val i (e j) = 0)
    (g : Y.group) : ∃ h : X.group, g.val.val.submatrix e e = h.val.val := by
  let A := g.val * Y.P⁻¹
  have hg := (system_orbit Y hy).generic g.val g.property
  have hout (i) (hi : i ∉ Set.range e) (j) : A.val i (e j) = 0 := by
    have hey := hg (MvPolynomial.X (i,e j)) (by rw [aeval_X]; exact ho i hi j)
    rw [aeval_X] at hey
    exact hey
  have hu : IsUnit (A.val.submatrix e e) := by
    apply IsUnit.of_mul_eq_one_right ((A⁻¹).val.submatrix e e)
    rw [← cut_mul _ _ _ hout,Units.inv_mul]
    refine Matrix.ext fun i j => ?_
    simp [Matrix.one_apply,e.injective.eq_iff]
  have hm : hu.unit * X.P ∈ X.group := by
    apply (((system_iff X).mp hx).inverse _).mp
    intro p hp
    let t : n × n → m × m := fun ij => (e ij.1,e ij.2)
    have he : flat (Y.P⁻¹).val ∘ t = flat (X.P⁻¹).val := by
      rw [← hb]
      rfl
    have H := hg (rename t p) (by rw [aeval_rename,he]; exact hp)
    rw [aeval_rename] at H
    exact H
  refine ⟨⟨_,hm⟩,?_⟩
  change _ = (g.val.val * (Y.P⁻¹).val).submatrix e e * X.P.val
  rw [cut_mul _ _ _ ho,hb,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

/-- Each effective comparison has its own total-weight curve. -/
def frame (X : HSys n) (H : Arch.Stage X) : WeightFrame k ℂ where
  ix := n
  B := (X.P⁻¹).val
  G := X.group
  W := (total_curve X H).choose
  orbit := system_orbit X H.generic
  total := (total_curve X H).choose_spec.1

theorem extended (hx : Arch.Stage X) (hy : Arch.Stage Y)
    (e : n ↪ m) (hb : (Y.P⁻¹).val.submatrix e e = (X.P⁻¹).val)
    (ho : ∀ i ∉ Set.range e, ∀ j, (Y.P⁻¹).val i (e j) = 0)
    (ht : ∀ t, (Y.T t).val.submatrix e e = (X.T t).val)
    (hz : ∀ t, ∀ i ∉ Set.range e, ∀ j, (Y.T t).val i (e j) = 0) :
    (frame X hx).Extends (frame Y hy) := by
  refine ⟨fun ij => (e ij.1,e ij.2),?_,?_⟩
  · change flat (Y.P⁻¹).val ∘ _ = flat (X.P⁻¹).val
    rw [← hb]
    rfl
  intro g
  change Y.group at g
  obtain ⟨h,he⟩ := cut_group hx.generic hy.generic e hb ho g
  refine ⟨h,?_⟩
  funext ij
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
  intro z hne
  let t := Units.mk0 z hne.2
  rw [Set.mem_ofPred_eq,Polynomial.IsRoot.def,Polynomial.eval_sub,sub_eq_zero]
  change matAt (pathMatrix g.val.val (frame Y hy).W (Y.P⁻¹).val) (t:ℂ) (e ij.1) (e ij.2) =
    matAt (pathMatrix h.val.val (frame X hx).W (X.P⁻¹).val) (t:ℂ) ij.1 ij.2
  have ty : matAt (frame Y hy).W (t:ℂ) = (Y.T (t,t)).val :=
    (total_curve Y hy).choose_spec.2 t
  have tx : matAt (frame X hx).W (t:ℂ) = (X.T (t,t)).val :=
    (total_curve X hx).choose_spec.2 t
  erw [matAt_path,matAt_path,ty,tx]
  have eq : (g.val.val * (Y.T (t,t)).val * (Y.P⁻¹).val).submatrix e e =
      h.val.val * (X.T (t,t)).val * (X.P⁻¹).val := by
    rw [cut_mul _ _ _ ho,cut_mul _ _ _ (hz _),ht,hb,he]
  exact congrArg (fun M => M ij.1 ij.2) eq

end NumericalBridge.Bounds
/-! # Bounded factorization in the effective numerical period ring

Only tensor closure, archimedean comparison and effective capture are used.
Neither CM realization nor any path or Kummer comparison enters this theorem. -/
namespace NumericalBridge.Bounds
open PeriodFactor PeriodFactor.Numbers PeriodFactor.FiniteMotion
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

structure Input (p : RSys.Pred qbar HT) : Prop where
  tensor : p.TensorClosed
  comparison : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (X : HSys n), p X → X.ArchComparison
  capture : ∀ S : Subalgebra k ℂ, (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
      (X : HSys n), p X → X.F id 0 = ⊤ → effective X → ∀ i j, (X.P⁻¹).val i j ∈ S) →
    generators ⊆ (S : Set ℂ)

structure Effective (p : RSys.Pred qbar HT) where
  ix : Type
  [dec : DecidableEq ix]
  [fin : Fintype ix]
  X : HSys ix
  mem : p X
  stage : Arch.Stage X
  inside : effective X

attribute [instance] Effective.dec Effective.fin
variable {p : RSys.Pred qbar HT}

def weights (V : Effective p) : WeightFrame k ℂ := frame V.X V.stage

def base (H : Input p) : Effective p where
  ix := Unit
  X := RSys.unit qbar HT
  mem := H.tensor.unit
  stage := Arch.Stage.of_filtration H.tensor H.comparison H.tensor.unit Entry.unit
  inside := FrameFamily.eff_unit

def combine (H : Input p) (V U : Effective p) : Effective p where
  ix := V.ix ⊕ U.ix
  X := V.X.sum U.X
  mem := H.tensor.sum V.mem U.mem
  stage := Arch.Stage.of_filtration H.tensor H.comparison (H.tensor.sum V.mem U.mem)
    (Entry.sum V.stage.F_zero U.stage.F_zero)
  inside := (FrameFamily.combined V.inside U.inside).1

theorem tower (H : Input p) : WeightTower P (weights (p := p)) where
  inside V := by
    apply Algebra.adjoin_le
    rintro _ ⟨ij,rfl⟩
    exact V.inside ij
  capture := by
    apply Algebra.adjoin_le
    apply H.capture
    intro n dec fin X hx hf he i j
    let V : Effective p := ⟨n,X,hx,Arch.Stage.of_filtration H.tensor H.comparison hx hf,he⟩
    apply (le_iSup (fun W : Effective p => (weights W).stage) V : _ ≤ _)
    exact Algebra.subset_adjoin ⟨(i,j),rfl⟩
  joint V U := by
    refine ⟨combine H V U,?_,?_⟩
    · let e : V.ix ↪ V.ix ⊕ U.ix := ⟨Sum.inl,Sum.inl_injective⟩
      apply extended V.stage (combine H V U).stage e rfl _ (fun _ => rfl)
      · intro t i hi j
        cases i with
        | inl i => exact (hi ⟨i,rfl⟩).elim
        | inr i => rfl
      · intro i hi j
        cases i with
        | inl i => exact (hi ⟨i,rfl⟩).elim
        | inr i => rfl
    · let e : U.ix ↪ V.ix ⊕ U.ix := ⟨Sum.inr,Sum.inr_injective⟩
      apply extended U.stage (combine H V U).stage e rfl _ (fun _ => rfl)
      · intro t i hi j
        cases i with
        | inr i => exact (hi ⟨i,rfl⟩).elim
        | inl i => rfl
      · intro i hi j
        cases i with
        | inr i => exact (hi ⟨i,rfl⟩).elim
        | inl i => rfl

/-- The local argument directly bounds each factorization before selecting
any global degree. Its bound comes from the original frame of the element. -/
theorem Input.factorization (H : Input p) (a : P) (ha : a ≠ 0) :
    ∃ d : ℕ, FactorBound a d ∧
      (¬ IsUnit a → ∃ l : List P, l.prod = a ∧ (∀ b ∈ l, Irreducible b) ∧ l.length ≤ d) := by
  let _ : Nonempty (Effective p) := ⟨base H⟩
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨d,hd⟩ := (tower H).bounded ha
  exact ⟨d,hd,hd.atoms⟩

/-- The same tower even supplies a single degree, additive on nonzero products. -/
theorem Input.bounded (H : Input p) : BoundedPeriods := by
  let _ : Nonempty (Effective p) := ⟨base H⟩
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨D,_⟩ := (tower H).degree
  exact ⟨D,fun _ ha => ⟨D.bound ha,(D.bound ha).atoms⟩⟩

end NumericalBridge.Bounds

namespace NumericalBridge
open PeriodFactor PeriodFactor.Numbers

theorem bounded_of_finite_source (h : HasFiniteSource) : BoundedPeriods := by
  obtain ⟨p,H⟩ := h
  exact Bounds.Input.bounded (p := p) ⟨H.tensor,H.comparison,H.capture⟩

theorem bounded_factorization (h : HasFiniteSource) :
    ∀ a : P, a ≠ 0 → ∃ d : ℕ, FactorBound a d ∧
      (¬ IsUnit a → ∃ l : List P, l.prod = a ∧ (∀ b ∈ l, Irreducible b) ∧ l.length ≤ d) := by
  obtain ⟨p,H⟩ := h
  exact Bounds.Input.factorization (p := p) ⟨H.tensor,H.comparison,H.capture⟩

end NumericalBridge
#check NumericalBridge.Bounds.Input.factorization
#check NumericalBridge.Bounds.Input.bounded
#check NumericalBridge.bounded_of_finite_source
#check NumericalBridge.bounded_factorization
#print axioms NumericalBridge.Bounds.Input.factorization
#print axioms NumericalBridge.Bounds.Input.bounded
#print axioms NumericalBridge.bounded_of_finite_source
#print axioms NumericalBridge.bounded_factorization
