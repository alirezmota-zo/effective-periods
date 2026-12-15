import OAI.NumberTheory.Transcendence.Groups.Affine.Defs

/-! # Basic opens and the vanishing criterion for the comparison topology -/
namespace NumericalBridge
open OAI.NumberTheory.Transcendence.Groups

private theorem principal_inside {X : Type} [Preaffine X] {x : X} {u : Set X}
    (hu : ZOpen u) (hx : x ∈ u) :
    ∃ f : coords X, f.val x ≠ 0 ∧ ∀ y, f.val y ≠ 0 → y ∈ u := by
  change TopologicalSpace.GenerateOpen
    (Set.range (fun f : coords X => {z | f.val z ≠ 0})) u at hu
  induction hu with
  | basic u h =>
    obtain ⟨f,rfl⟩ := h
    exact ⟨f,hx,fun _ h => h⟩
  | univ =>
    exact ⟨1,one_ne_zero,fun _ _ => Set.mem_univ _⟩
  | inter v w _ _ iv iw =>
    obtain ⟨f,hf,hv⟩ := iv hx.1
    obtain ⟨g,hg,hw⟩ := iw hx.2
    refine ⟨f*g,mul_ne_zero hf hg,fun y h => ?_⟩
    change f.val y * g.val y ≠ 0 at h
    exact ⟨hv _ (left_ne_zero_of_mul h),hw _ (right_ne_zero_of_mul h)⟩
  | sUnion S _ ih =>
    obtain ⟨v,hv,hy⟩ := Set.mem_sUnion.mp hx
    obtain ⟨f,hf,he⟩ := ih v hv hy
    exact ⟨f,hf,fun y h => Set.mem_sUnion.mpr ⟨v,hv,he y h⟩⟩

theorem mem_closure {X : Type} [Preaffine X] {s : Set X} {x : X} :
    x ∈ zClosure s ↔ ∀ f : coords X, (∀ y ∈ s, f.val y = 0) → f.val x = 0 := by
  letI := zariski X
  change x ∈ closure s ↔ _
  rw [mem_closure_iff]
  constructor
  · intro hx f hf
    by_contra hn
    have ho : IsOpen {z | f.val z ≠ 0} := TopologicalSpace.GenerateOpen.basic _ ⟨f,rfl⟩
    obtain ⟨y,hy,hs⟩ := hx _ ho hn
    exact hy (hf y hs)
  · intro h u hu hx
    obtain ⟨f,hf,he⟩ := principal_inside hu hx
    by_contra hn
    exact hf (h f (fun y hy => Classical.byContradiction fun hne => hn ⟨y,he y hne,hy⟩))

end NumericalBridge
