import DescentSolution

/-! # From complex splittings to the numerical block system -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion PeriodFactor.Numbers.Galois
open Frame Projectors ReflectionPoint FrameTower
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Exponential
open NumberField
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000

variable {F L : Frame}

theorem column_defined (e : F.ι ↪ L.ι) :
    Defined (column (S := F) (L := L) e) := by
  intro σ
  ext i j
  simp [column,apply_ite]

theorem restrict_alg {e : F.ι ↪ L.ι} {U : Matrix L.ι L.ι k} {W : Matrix F.ι F.ι k}
    (h : Inter (column (S := F) (L := L) e)
      (U.map (algebraMap k ℂ)) (W.map (algebraMap k ℂ))) :
    U.submatrix e e = W := by
  refine Matrix.ext fun i j => (algebraMap k ℂ).injective ?_
  have eq := congrArg (fun Z => Z (e i) j) h
  try dsimp only at eq
  rw [read_column,read_inside] at eq
  exact eq

variable {V : ℕ → Frame} {s : ℕ → Finset ℕ} {A : Projectors.Data V s}

/-- Within the original comparison basis the complex cocharacter acts by the
first Hodge coordinate. At two only the displayed intertwining is needed. -/
structure Chart (A : Projectors.Data V s) (n : ℕ) where
  X : RSys qbar HT (V n).ι
  comparison : (X.P⁻¹).val = (V n).B
  stage : Arch.Stage X
  hodge : (X.T Arch.param).val * (V n).B = (V n).B * (A.D n).mu 2

def Chart.arch {n : ℕ} (H : Chart A n) (R : Solution A) : ArchData (R.q n) where
  X := H.X
  comparison := H.comparison
  stage := H.stage
  conjugate := by
    obtain ⟨U,⟨a,ha,ea⟩,hu,eq⟩ := R.conjugate n
    let y := (Mot.rep (V n) (R.q n)).val
    have hy : y.val * (V n).B = (V n).B * (R.q n).val.map (algebraMap k ℂ) := (R.q n).acts
    have e : y * a = a * H.X.T Arch.param := by
      apply Units.ext
      apply (V n).orbit.unit.mul_left_inj.mp
      rw [Units.val_mul,Units.val_mul,Matrix.mul_assoc,ea,← Matrix.mul_assoc,hy,eq,
        Matrix.mul_assoc (V n).B,U.nonsing_inv_mul_cancel_right _
          (U.isUnit_iff_isUnit_det.mp hu),Matrix.mul_assoc a.val,H.hodge,
        ← Matrix.mul_assoc a.val,ea,Matrix.mul_assoc]
    refine ⟨a⁻¹,(V n).X.group.inv_mem ha,?_⟩
    change _ = a⁻¹ * y * (a⁻¹)⁻¹
    rw [inv_inv,mul_assoc,e,inv_mul_cancel_left]

structure Subsequence (A : Projectors.Data V s) where
  a : ℕ → ℕ
  emb : ∀ {n m : ℕ}, n ≤ m → (V (a n)).ι ↪ (V (a m)).ι
  ok : ∀ {n m : ℕ} (h : n ≤ m), (V (a n)).Includes (V (a m)) (emb h)
  ident : ∀ n i, emb (le_refl n) i = i
  comp : ∀ {n m l : ℕ} (h : n ≤ m) (t : m ≤ l) i, emb (h.trans t) i = emb t (emb h i)
  compat : ∀ {n m : ℕ} (h : n ≤ m),
    Along (column (S := V (a n)) (L := V (a m)) (emb h)) (A.D (a m)) (A.D (a n))

namespace Subsequence
variable (C : Subsequence A)

def tower : FrameTower := ⟨V ∘ C.a, C.emb, C.ok, C.ident, C.comp⟩

def doubling (R : Solution A) : C.tower.motions.Limit :=
  ⟨fun n => R.q (C.a n),fun _ _ h => Mot.ext
    (restrict_alg (R.pair _ _ _ (column_defined (C.emb h)) (C.compat h)))⟩

end Subsequence

structure Inventory (A : Projectors.Data V s) (C : Subsequence A) where
  chart : ∀ n, Chart A n
  loc : ∀ n, C.tower.Place (V n)
  align : ∀ n, Along (column (S := V n) (L := C.tower.sys (loc n).n) (loc n).e)
    (A.D (C.a (loc n).n)) (A.D n)
  eff : ∀ n, (V (C.a n)).Effective
  hit : ∀ x : P, ∃ n, ∃ u v : (V (C.a n)).ι, (V (C.a n)).B u v = P.val x

namespace Inventory
variable {C : Subsequence A} (I : Inventory A C) (R : Solution A)

theorem read (n : ℕ) : (I.loc n).read (C.doubling R) = R.q n :=
  Mot.ext (restrict_alg (R.pair _ _ _ (column_defined (F := V n)
    (L := C.tower.sys (I.loc n).n) (I.loc n).e) (I.align n)))

def system : C.tower.System (C.doubling R) where
  eff := I.eff
  hit := I.hit
  main n := (I.chart (C.a n)).arch R
  J := ℕ
  obj := V
  loc := I.loc
  aux n := (I.read R n).symm ▸ (I.chart n).arch R

def CM : Prop := ∀ K : IntermediateField ℚ k, ∀ [NumberField K] [IsCMField K],
  ∀ p : CMType K, ∃ n, CMGeometry.Models (I.chart n).X p

theorem cm (h : I.CM) : CMComparisons (I.system R).blocks C.tower.label := by
  apply FrameTower.System.cm
  intro K _ _ p
  obtain ⟨n,hn⟩ := h K p
  refine ⟨Sum.inr n,?_⟩
  change CMGeometry.Models (show ArchData ((I.loc n).read (C.doubling R)) from
    (I.read R n).symm ▸ (I.chart n).arch R).X p
  have val {m z : (V n).Mot} (e : m = z) (D : ArchData m) :
      (show ArchData z from e ▸ D).X = D.X := by cases e; rfl
  rw [val]
  exact hn
end Inventory

variable {C : Subsequence A}
structure Marked (C : Subsequence A) {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (B : Matrix ι ι ℂ) where
  X : RSys qbar HT ι
  gen : X.Generic
  comparison : (X.P⁻¹).val = B
  loc : C.tower.Place (frameOf X gen)
  weights : Along (column (S := frameOf X gen) (L := C.tower.sys loc.n) loc.e)
    (A.D (C.a loc.n)) (grid w)

def Marked.install {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} {B : Matrix ι ι ℂ}
    (M : Marked C w B) (R : Solution A) : Installed (C.doubling R) w B where
  X := M.X
  gen := M.gen
  comparison := M.comparison
  loc := M.loc
  doubles := restrict_alg (R.mark _ w _
    (column_defined (F := frameOf M.X M.gen) (L := C.tower.sys M.loc.n) M.loc.e) M.weights)

end NumericalBridge
#print axioms NumericalBridge.Inventory.cm
#print axioms NumericalBridge.Marked.install
