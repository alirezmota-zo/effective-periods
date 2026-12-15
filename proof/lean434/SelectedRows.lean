import UnitTarget

/-! # Effective witnesses without a universal reverse period comparison -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion OddReflection Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Exponential
open EulerGap Depth.Ordinary NumberField
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
variable {p : RSys.Pred qbar HT}

structure Selected (p : RSys.Pred qbar HT) where
  tensor : p.TensorClosed
  comparison : ∀ ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι] (X : RSys qbar HT ι), p X → X.ArchComparison
  single : ∀ x : P, ∃ c : Cell, p c.X ∧ effective c.X ∧ ∃ u v : c.ι, c.sys.B u v = P.val x
  cm : ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
    ∀ m : CMType K, ∃ c : Cell, p c.X ∧ effective c.X ∧ CMGeometry.Models c.X m
  log : ∀ x : ℂ, IsAlgebraic ℚ (Complex.exp x) → p (TMatrix.step 0 x).toSys
  path : ∀ n : ℕ, p (Depth.Ordinary.adapted (n+1)).toSys
  longer : ∀ n : ℕ, ∀ w : Fin (n+2) → ℂ, unitWord w → allowedEnds w →
    Nonempty (SegmentMatrix p (n+1) (segmentValue 0 1 w))

private lemma level_period (a : ℕ) :
    lowerWeights {(tau:ℂ)} (raw true) a ≤ P := by
  apply Algebra.adjoin_le
  rintro x (hx|hx)
  · rw [Set.mem_singleton_iff.mp hx]
    exact tau.property
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨_,hr⟩ := Set.mem_iUnion.mp hn
  exact raw_le true _ hr

theorem SegmentMatrix.entries {n : ℕ} {x : ℂ} (A : SegmentMatrix p n x) (cl : p.TensorClosed) :
    ∀ i j, (A.row cl).N i j ∈ P := by
  intro i j
  by_cases he : i = j
  · subst j
    rw [(A.row cl).shape.diag]
    exact P.one_mem
  rcases lt_or_ge ((A.row cl).w i) ((A.row cl).w j) with h|h
  · exact level_period _ (A.gaps _ _ h)
  rw [(A.row cl).shape.zero _ _ he h]
  exact P.zero_mem

namespace Selected
variable (H : Selected p)
def family : FrameFamily p where
  closed := H.tensor
  comparison := fun _ _ _ X h => (H.comparison X h).generic
  bound := by
    intro S hs
    rw [show AlgebraKZ = P from exact_ring]
    intro x hx
    obtain ⟨c,hc,heff,u,v,he⟩ := H.single ⟨x,hx⟩
    change (c.X.P⁻¹).val u v = x at he
    rw [← he]
    exact hs _ hc heff u v

def linked : Graded p w zetaB := Graded.linked H.family (H.path 7)
def logs (x : ℂ) (h : IsAlgebraic ℚ (Complex.exp x)) :
    Graded p w₂ (MixedOrbit.D w₂ * N₂ x) := Graded.log_frame H.tensor x (H.log x h)
def associator (n : ℕ) : Graded p deg (MixedOrbit.D deg * signedN (n+1)) :=
  Graded.signed H.tensor (H.path n)
def two : Graded p w₂ logB :=
  H.logs (logTwo:ℂ) (by
    rw [coe_logTwo,Complex.exp_log (by norm_num : (2:ℂ) ≠ 0)]
    simpa using (isAlgebraic_rat ℚ (A := ℂ) 2))

def logRow (big : Bool) (x : ℂ) (h : IsAlgebraic ℚ (Complex.exp x)) : GeoRow p big 0 x where
  ι := Fin 2
  N := N₂ x
  w := w₂
  o := 0
  j := 1
  shape := by
    constructor
    · intro i; fin_cases i <;> rfl
    intro i j he hl
    fin_cases i <;> fin_cases j <;> simp_all [w₂,N₂]
  below := fun _ _ ht hu => by omega
  start := rfl
  finish := rfl
  value := rfl
  inside i := by
    fin_cases i
    · exact (baseAlg big).one_mem
    exact raw_base big 0 (show x ∈ raw big 0 from Or.inl ⟨rfl,h⟩)
  place := H.logs x h

theorem logEntries (big : Bool) (x : ℂ) (h : IsAlgebraic ℚ (Complex.exp x)) :
    ∀ i j, (H.logRow big x h).N i j ∈ P := by
  have hx : x ∈ P := raw_le big 0 (show x ∈ raw big 0 from Or.inl ⟨rfl,h⟩)
  change ∀ i j : Fin 2, N₂ x i j ∈ P
  intro i j
  fin_cases i <;> fin_cases j <;> simp [N₂,hx]

include H in
theorem row (big : Bool) (n : ℕ) (x : ℂ) (h : x ∈ raw big n) :
    ∃ R : GeoRow p big n x, ∀ i j, R.N i j ∈ P := by
  rcases h with ⟨rfl,hx⟩ | ⟨d,m,hp,hl,hs,rfl⟩ | ⟨rfl,hx⟩
  · exact ⟨H.logRow big x hx,H.logEntries _ _ hx⟩
  · obtain ⟨j,hj,he⟩ := signed_raw m hp hl hs
    exact ⟨{ ι := OAI.NumberTheory.Transcendence.Curves.Word Bool (n+1)
             N := signedN (n+1)
             w := deg
             o := origin _
             j := j
             shape := signed_shape _
             below := signed_below _ _ _
             start := rfl
             finish := hj
             value := he
             inside := fun l => signed_entries _ l _
             place := H.associator n }, fun i j => base_le big (signed_entries i j big)⟩
  cases n with
  | zero =>
    have h := segment_one_log hx
    exact ⟨H.logRow true x h,H.logEntries _ _ h⟩
  | succ n =>
    obtain ⟨w,hw,he,rfl⟩ := (segmentsAt_admissible (d:=n+1) x).mp hx
    obtain ⟨M⟩ := H.longer n w hw he
    exact ⟨M.row H.tensor,M.entries H.tensor⟩

include H in
theorem join (t : Test) : ∃ R : Joint p t, ∀ i j, R.N i j ∈ P := by
  classical
  rcases t with ⟨big,n,q,x,hx⟩
  let J := Fin q
  let W (j : J) := (H.row big n (x j) (hx j)).choose
  let ι := Σ j : J, (W j).ι
  let w : ι → ℕ := fun i => (W i.1).w i.2
  let N : Matrix ι ι ℂ := blockDiagonal' (fun j => (W j).N)
  let o (j : J) : ι := ⟨j,(W j).o⟩
  let g (j : J) : ι := ⟨j,(W j).j⟩
  obtain ⟨hm⟩ := Graded.sums H.tensor (fun j => (W j).ι) (fun j => (W j).w) (fun j => (W j).N) (fun j => (W j).place)
  refine ⟨⟨ι,N,w,o,g,?_,?_,fun j => (W j).start, fun j => (W j).finish,?_,?_,hm⟩,?_⟩
  · constructor
    · rintro ⟨j,u⟩
      exact (blockDiagonal'_apply_eq _ _ _ _).trans ((W j).shape.diag u)
    rintro ⟨j,u⟩ ⟨k,v⟩ h hle
    by_cases e : j = k
    · subst k
      exact (blockDiagonal'_apply_eq _ _ _ _).trans
        ((W j).shape.zero u v (fun hv => h (by rw [hv])) hle)
    exact blockDiagonal'_apply_ne _ _ _ e
  · rintro ⟨j,u⟩ ⟨k,v⟩ hlo hhi
    by_cases e : j = k
    · subst k
      rw [show N ⟨j,u⟩ ⟨j,v⟩ = (W j).N u v from blockDiagonal'_apply_eq _ _ _ _]
      exact (W j).below u v hlo hhi
    rw [show N ⟨j,u⟩ ⟨k,v⟩ = 0 from blockDiagonal'_apply_ne _ _ _ e]
    exact zero_mem _
  · intro j
    exact (blockDiagonal'_apply_eq _ _ _ _).trans (W j).value
  · rintro j ⟨k,v⟩
    by_cases e : j = k
    · subst k
      rw [show N (o j) ⟨j,v⟩ = (W j).N (W j).o v from blockDiagonal'_apply_eq _ _ _ _]
      exact (W j).inside _
    rw [show N (o j) ⟨k,v⟩ = 0 from blockDiagonal'_apply_ne _ _ _ e]
    exact zero_mem _
  rintro ⟨j,u⟩ ⟨k,v⟩
  change N ⟨j,u⟩ ⟨k,v⟩ ∈ P
  by_cases e : j = k
  · subst k
    rw [show N ⟨j,u⟩ ⟨j,v⟩ = (W j).N u v from blockDiagonal'_apply_eq _ _ _ _]
    exact (H.row big n (x j) (hx j)).choose_spec u v
  rw [show N ⟨j,u⟩ ⟨k,v⟩ = 0 from blockDiagonal'_apply_ne _ _ _ e]
  exact P.zero_mem
end Selected
end NumericalBridge
#print axioms NumericalBridge.Selected.join
