import PeriodFactor.HarmonicBase

/-!
# Exhaustion through weight eight

The enumeration is ordered by weight, then by decreasing lexicographic order.
Its completeness follows by recursion on the available weight. The displayed
list makes the conjunction of individual cases reduce directly in the kernel.
-/

namespace PeriodFactor.Harmonic

/-- Positive compositions of n with at most the given number of parts. -/
private def parts : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | _+1, 0 => [[]]
  | d+1, n+1 => (List.range (n+1)).flatMap fun r =>
      (parts d r).map ((n+1-r) :: ·)

private theorem mem_parts {d : ℕ} {w : List ℕ}
    (hp : ∀ a ∈ w, 0 < a) (hw : w.sum ≤ d) : w ∈ parts d w.sum := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => simp [parts]
    | cons a u =>
      have ha := hp a List.mem_cons_self
      rw [List.sum_cons] at hw
      omega
  | succ d ih =>
    cases w with
    | nil => simp [parts]
    | cons a u =>
      have ha := hp a List.mem_cons_self
      rw [List.sum_cons] at hw ⊢
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show a + u.sum ≠ 0 by omega)
      rw [hn,parts]
      refine List.mem_flatMap.mpr ⟨u.sum,List.mem_range.mpr (by omega),?_⟩
      exact List.mem_map.mpr ⟨u,ih (fun b hb => hp b (List.mem_cons_of_mem a hb))
        (by omega),by rw [show n+1-u.sum = a by omega]⟩

/-- All nonempty admissible words of weight at most eight. -/
def small : List (List ℕ) :=
  [[2],[3],[2,1],[4],[3,1],[2,2],[2,1,1],[5],[4,1],[3,2],[3,1,1],[2,3],[2,2,1],[2,1,2],
   [2,1,1,1],[6],[5,1],[4,2],[4,1,1],[3,3],[3,2,1],[3,1,2],[3,1,1,1],[2,4],[2,3,1],[2,2,2],
   [2,2,1,1],[2,1,3],[2,1,2,1],[2,1,1,2],[2,1,1,1,1],[7],[6,1],[5,2],[5,1,1],[4,3],[4,2,1],
   [4,1,2],[4,1,1,1],[3,4],[3,3,1],[3,2,2],[3,2,1,1],[3,1,3],[3,1,2,1],[3,1,1,2],[3,1,1,1,1],
   [2,5],[2,4,1],[2,3,2],[2,3,1,1],[2,2,3],[2,2,2,1],[2,2,1,2],[2,2,1,1,1],[2,1,4],[2,1,3,1],
   [2,1,2,2],[2,1,2,1,1],[2,1,1,3],[2,1,1,2,1],[2,1,1,1,2],[2,1,1,1,1,1],[8],[7,1],[6,2],
   [6,1,1],[5,3],[5,2,1],[5,1,2],[5,1,1,1],[4,4],[4,3,1],[4,2,2],[4,2,1,1],[4,1,3],[4,1,2,1],
   [4,1,1,2],[4,1,1,1,1],[3,5],[3,4,1],[3,3,2],[3,3,1,1],[3,2,3],[3,2,2,1],[3,2,1,2],
   [3,2,1,1,1],[3,1,4],[3,1,3,1],[3,1,2,2],[3,1,2,1,1],[3,1,1,3],[3,1,1,2,1],[3,1,1,1,2],
   [3,1,1,1,1,1],[2,6],[2,5,1],[2,4,2],[2,4,1,1],[2,3,3],[2,3,2,1],[2,3,1,2],[2,3,1,1,1],
   [2,2,4],[2,2,3,1],[2,2,2,2],[2,2,2,1,1],[2,2,1,3],[2,2,1,2,1],[2,2,1,1,2],[2,2,1,1,1,1],
   [2,1,5],[2,1,4,1],[2,1,3,2],[2,1,3,1,1],[2,1,2,3],[2,1,2,2,1],[2,1,2,1,2],[2,1,2,1,1,1],
   [2,1,1,4],[2,1,1,3,1],[2,1,1,2,2],[2,1,1,2,1,1],[2,1,1,1,3],[2,1,1,1,2,1],[2,1,1,1,1,2],
   [2,1,1,1,1,1,1]]

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem small_eq : small =
    ((List.range 9).flatMap (parts 8)).filter (fun u => 1 < u.headD 0) := by
  rfl

theorem mem_small {w : List ℕ} (h : Adm w) (hne : w ≠ []) (hw : w.sum ≤ 8) :
    w ∈ small := by
  rw [small_eq]
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨w.sum,List.mem_range.mpr (by omega),mem_parts h.1 hw⟩,?_⟩
  cases w with
  | nil => contradiction
  | cons a u => exact decide_eq_true (h.2 a u rfl)

theorem small_length : small.length = 127 := rfl

theorem small_nodup : small.Nodup := by decide +kernel

theorem mem_small_iff {w : List ℕ} :
    w ∈ small ↔ Adm w ∧ w ≠ [] ∧ w.sum ≤ 8 := by
  refine ⟨fun hw => ?_,fun ⟨h,hne,hs⟩ => mem_small h hne hs⟩
  have all : small.all (fun u => decide
      (u.sum ≤ 8 ∧ 1 < u.headD 0 ∧ ∀ a ∈ u, 0 < a)) = true := by rfl
  obtain ⟨hs,hh,hp⟩ := of_decide_eq_true (List.all_eq_true.mp all w hw)
  refine ⟨⟨hp,?_⟩,?_,hs⟩
  · rintro a u rfl
    exact hh
  · rintro rfl
    simp at hh

/-- The nested conjunction ends in True, including the final word as a separate case. -/
def AllP (P : List ℕ → Prop) : List (List ℕ) → Prop
  | [] => True
  | w::ws => P w ∧ AllP P ws

theorem AllP.of_mem {P : List ℕ → Prop} {ws : List (List ℕ)}
    (hs : AllP P ws) {w : List ℕ} (hw : w ∈ ws) : P w := by
  induction ws with
  | nil => contradiction
  | cons u us ih =>
    rw [AllP] at hs
    rcases List.mem_cons.mp hw with rfl | h
    · exact hs.1
    · exact ih hs.2 h

theorem small_cases {P : List ℕ → Prop} {w : List ℕ}
    (h : Adm w) (hne : w ≠ []) (hw : w.sum ≤ 8) (hp : AllP P small) : P w :=
  hp.of_mem (mem_small h hne hw)

end PeriodFactor.Harmonic
