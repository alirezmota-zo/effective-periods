import WordGeometry
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence
import OAI.NumberTheory.Transcendence.Curves.Integrals.Words

/-!
# From the analytic Knizhnik–Zamolodchikov path to the linked quotient
The analytic differential equation and boundary conditions determine all
admissible coefficients. The shuffle antipode supplies the inverse series.
The matrix in this file is the adapted frame of LiStep at the root 1.
-/
noncomputable section
namespace NumericalBridge.Depth.KZBridge
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Curves Curves.Series MixedTate MixedTate.Hoffman Groups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

variable {A : Words ℂ Bool}


theorem realizes (h : IsKZ A) : Realizes A := fun _ hs => h.mzv hs

structure Seed (A : Words ℂ Bool) : Prop extends IsShuffle A where
  letter (b : Bool) : A [b] = 0
  values : Realizes A

theorem seed_of_kz (h : IsKZ A) : Seed A :=
  ⟨h.toIsShuffle,h.letter,realizes h⟩

variable (h : Seed A)

def data : SeriesData (Words ℂ Bool) where
  c := Series.get
  product u v w := by
    rw [Series.mul_apply _ _ (by trivial),sum_splits]
    rfl
  X := X false
  Y := X true
  xpow a w := by
    have hp : (X false : Words ℂ Bool)^a = W (List.replicate a false) := by
      induction a with
      | zero => simp
      | succ a ih => rw [pow_succ',ih,List.replicate_succ,W_cons]
    rw [hp]
    simp [eq_comm]
  y w := by simp [eq_comm]
  A := A
  I := antipode A
  inv := h.toIsShuffle.antipode_mul
  shuffle := h.toIsShuffle
  zero := h.letter _
  values := h.values

def gen (A : Words ℂ Bool) : Bool → Words ℂ Bool
  | false => X false
  | true => antipode A * X true * A

def column (A : Words ℂ Bool) (l : List Bool) : Words ℂ Bool :=
  A * (l.map (gen A)).prod

theorem read_column (l : List Bool) : (data h).colWord l = column A l := by
  have hg : (data h).gen = gen A := by funext b; cases b <;> rfl
  rw [SeriesData.colWord,hg]; rfl

include h

theorem A_order : (A-1).OrderGE 2 := by
  intro l hl
  cases l with
  | nil => simp only [← aug_apply, map_sub, h.toIsShuffle.aug, map_one, sub_self]
  | cons b l =>
    cases l with
    | nil => rw [Series.sub_apply,h.letter]; simp
    | cons => simp at hl; omega

theorem gen_order (b) : (gen A b - X b).OrderGE 3 := by
  cases b
  · simp [gen]
  · have ha : (antipode A-1).OrderGE 2 := by
      have h1 : antipode (1 : Words ℂ Bool) = 1 := by ext l; cases l <;> simp
      rw [← h1, ← map_sub]
      intro l hl
      rw [antipode_apply, A_order h _ (by simpa using hl), mul_zero]
    rw [gen, show antipode A * X true * A - X true =
      (antipode A-1) * X true * A + X true * (A-1) from by noncomm_ring]
    exact ((ha.mul (orderGE_X _)).mul_right _).add ((orderGE_X _).mul (A_order h))

omit h in
theorem aug_gen (A : Words ℂ Bool) (b) : aug (gen A b) = 0 := by
  cases b <;> simp [gen]

theorem prod_order (l : List Bool) :
    ((l.map (gen A)).prod - W l).OrderGE (l.length + 2) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, W_cons, List.length_cons,
        show gen A b * (l.map (gen A)).prod - X b * W l =
          (gen A b - X b) * (l.map (gen A)).prod + X b * ((l.map (gen A)).prod - W l) from by
            rw [sub_mul, mul_sub]; abel]
    exact (((gen_order h b).mul (orderGE_prod (aug_gen A) l)).mono (by omega)).add
      (((orderGE_X b).mul ih).mono (by omega))

theorem column_order (l : List Bool) :
    (column A l - W l).OrderGE (l.length + 2) := by
  rw [column, show A * (l.map (gen A)).prod - W l =
    (A - 1) * (l.map (gen A)).prod + ((l.map (gen A)).prod - W l) from by
      rw [sub_mul, one_mul]; abel]
  exact (((A_order h).mul (orderGE_prod (aug_gen A) l)).mono (by omega)).add
    (prod_order h l)

def matrix (n : ℕ) : TMatrix (Curves.Word Bool n) :=
  .ofMatrix (fun i => i.val.length)
    (Matrix.of fun i j => tatePeriod ^ j.val.length * column A j i)
    (by
      intro i j hij
      dsimp only at hij
      have he := column_order h j.val i.val (by omega)
      rw [Series.sub_apply, W_apply, sub_eq_zero] at he
      rw [Matrix.of_apply, he]
      simp only [← BWord.ext_iff, iff_true_intro (show Bound.top.Allows i.val.length from trivial),
        and_true, eq_comm (a:=j) (b:=i)]
      split
      · subst j; simp
      · simp)

def wordEquiv : Curves.Word Bool 8 ≃ Short where
  toFun w := ⟨w.val,w.isLe⟩
  invFun w := ⟨w.val,w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exact_frame : (matrix h 8).P.val = frame (data h) wordEquiv := by
  ext i j
  rw [frame,Matrix.of_apply,read_column h]
  rfl

variable {p : RSys.Pred qbar HT}

def source (hg : p (matrix h 8).toSys) : SourcePath p where
  mon := Words ℂ Bool
  D := data h
  ix := Curves.Word Bool 8
  w := wordEquiv
  Y := matrix h 8
  geometric := hg
  deg _ := rfl
  compare j := by
    rw [exact_frame h]
    exact Submodule.subset_span ⟨j,rfl⟩

theorem triangle_geometric (hg : p (matrix h 8).toSys) (F : FrameFamily p) :
    p triangle.toSys := (source h hg).tri F

end NumericalBridge.Depth.KZBridge
#print axioms NumericalBridge.Depth.KZBridge.realizes
#print axioms NumericalBridge.Depth.KZBridge.triangle_geometric
