import PeriodFactor.Window

/-! # It suffices to supply compatible entries on a spanning family -/
noncomputable section
namespace PeriodFactor.Numbers.Window
open RightDescent MvPolynomial FiniteMotion
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

namespace Block
variable {F : Block} {l : Dual} {a b : P} {r s : Row}

theorem fits_zero (F : Block) (l : Dual) : F.Fits l 0 [] :=
  ⟨C 0,by simp [value],by rw [variation,directional_C]; simp [read]⟩

theorem Fits.add (h : F.Fits l a r) (g : F.Fits l b s) : F.Fits l (a+b) (r++s) := by
  obtain ⟨p,hp,dp⟩ := h
  obtain ⟨q,hq,dq⟩ := g
  refine ⟨p+q,?_,?_⟩
  · rw [value,map_add,← value,← value,hp,hq]
    rfl
  · rw [variation,directional_add,← variation,← variation,dp,dq]
    simp [read]

def scale (c : k) (r : Row) : Row := r.map (fun z => (c • z.1, z.2))

theorem read_scale (l : Dual) (c : k) (r : Row) : read l (scale c r) = c • read l r := by
  induction r with
  | nil => simp [scale,read]
  | cons p r ih =>
    change l p.2 • c • p.1 + read l (scale c r) = c • (l p.2 • p.1 + read l r)
    rw [ih,smul_add,smul_comm (l p.2) c]

theorem Fits.scaleBy (h : F.Fits l a r) (c : k) : F.Fits l (c • a) (scale c r) := by
  obtain ⟨p,hp,dp⟩ := h
  refine ⟨C c * p,?_,?_⟩
  · rw [value,map_mul,aeval_C,← value,hp,← Algebra.smul_def]
    exact (map_smul P.val c a).symm
  · rw [variation,directional_mul,directional_C,zero_mul,add_zero,aeval_C,← variation,dp,
      read_scale,← Algebra.smul_def]
    exact (map_smul P.val c (read l r)).symm

end Block

structure Family where
  J : Type
  x : J ↪ P
  r : J → Row
  w : J → ℕ
  span : Submodule.span k (Set.range x) = ⊤
  lower : ∀ j, ∀ p ∈ r j,
    p.1 ∈ Submodule.span k (x '' {i | w i < w j}) ∨ ∃ c : k, p.2 = (c : ℂ)
  t : J
  tate : x t = tau
  fixed : ∀ p ∈ r t, ∃ c : k, p.2 = (c : ℂ)
  joint : ∀ s : Finset J, ∀ l : Dual, l 1 = 0 → ∃ F : Block, ∀ j ∈ s, F.Fits l (x j) (r j)

namespace Family
variable (T : Family)

def Valid (a : P) (r : Row) : Prop :=
  ∃ s : Finset T.J, ∀ (l : Dual) (F : Block), (∀ j ∈ s, F.Fits l (T.x j) (T.r j)) →
    F.Fits l a r

theorem valid (j : T.J) : T.Valid (T.x j) (T.r j) :=
  ⟨{j},fun _ _ h => h j (Finset.mem_singleton_self _)⟩


theorem extend (a : P) : ∃ r, T.Valid a r := by
  classical
  have ha : a ∈ Submodule.span k (Set.range T.x) := by rw [T.span]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    exact ⟨_,T.valid j⟩
  | zero => exact ⟨[],∅,fun l F _ => F.fits_zero l⟩
  | add a b _ _ ha hb =>
    obtain ⟨r,s,h⟩ := ha
    obtain ⟨r',s',h'⟩ := hb
    exact ⟨r++r',s ∪ s',fun l F hF =>
      (h l F (fun j hj => hF j (Finset.mem_union_left _ hj))).add
      (h' l F (fun j hj => hF j (Finset.mem_union_right _ hj)))⟩
  | smul c a _ ha =>
    obtain ⟨r,s,h⟩ := ha
    exact ⟨Block.scale c r,s,fun l F hF => (h l F hF).scaleBy c⟩

open scoped Classical in
def table (a : P) : Row :=
  if h : a ∈ Set.range T.x then T.r h.choose else (T.extend a).choose

theorem table_x (j : T.J) : T.table (T.x j) = T.r j := by
  have h : T.x j ∈ Set.range T.x := ⟨j,rfl⟩
  rw [table,dif_pos h,T.x.injective h.choose_spec]

theorem table_valid (a : P) : T.Valid a (T.table a) := by
  by_cases h : a ∈ Set.range T.x
  · obtain ⟨j,rfl⟩ := h
    rw [T.table_x]
    exact T.valid j
  rw [table,dif_neg h]
  exact (T.extend a).choose_spec

def cover : Cover where
  r := T.table
  localFit := by
    classical
    intro l hl a b
    obtain ⟨s,h⟩ := T.table_valid a
    obtain ⟨u,g⟩ := T.table_valid b
    obtain ⟨v,j⟩ := T.table_valid (a+b)
    obtain ⟨w,m⟩ := T.table_valid (a*b)
    obtain ⟨F,hF⟩ := T.joint ((s ∪ u) ∪ (v ∪ w)) l hl
    refine ⟨F,h l F ?_,g l F ?_,j l F ?_,m l F ?_⟩ <;>
      intro i hi <;> apply hF <;> simp only [Finset.mem_union] <;> tauto
  tate := by rw [← T.tate,T.table_x]; exact T.fixed
  J := T.J
  x := T.x
  w := T.w
  span := T.span
  lower := fun j => by rw [T.table_x]; exact T.lower j

theorem cover_entry (l : Dual) (j : T.J) : T.cover.D l (T.x j) = read l (T.r j) := by
  change read l (T.table (T.x j)) = _
  rw [T.table_x]

end Family
end PeriodFactor.Numbers.Window
