import PeriodFactor.HarmonicGenerators

/-! A stuffle preserves weight. The terms of maximal depth are ordinary
interleavings, since merging a pair of letters decreases depth. -/

namespace PeriodFactor.Harmonic

/-- Interleavings preserving both internal orders, without merging letters. -/
inductive Mix : List ℕ → List ℕ → List ℕ → Prop
  | nil : Mix [] [] []
  | left {x y t : List ℕ} (a : ℕ) : Mix x y t → Mix (a::x) y (a::t)
  | right {x y t : List ℕ} (a : ℕ) : Mix x y t → Mix x (a::y) (a::t)

private theorem mix_empty_left (y : List ℕ) : Mix [] y y := by
  induction y with
  | nil => exact Mix.nil
  | cons a y ih => exact Mix.right a ih

private theorem mix_empty_right (x : List ℕ) : Mix x [] x := by
  induction x with
  | nil => exact Mix.nil
  | cons a x ih => exact Mix.left a ih

private theorem stuff_cons_mem {a b : ℕ} {x y t : List ℕ} :
    t ∈ stuff (a::x) (b::y) ↔
    ((∃ s ∈ stuff x (b::y), a::s = t) ∨ (∃ s ∈ stuff (a::x) y, b::s = t)) ∨
      (∃ s ∈ stuff x y, (a+b)::s = t) := by
  change t ∈ (stuff x (b::y)).map (a::·) ++ (stuff (a::x) y).map (b::·) ++
    (stuff x y).map ((a+b)::·) ↔ _
  simp only [List.mem_append,List.mem_map]

theorem append_mem_stuff (x y : List ℕ) : x ++ y ∈ stuff x y := by
  induction x with
  | nil => simp [stuff]
  | cons a x ih =>
    cases y with
    | nil => simp [stuff,stuffStep]
    | cons b y => exact stuff_cons_mem.mpr (Or.inl (Or.inl ⟨_,ih,rfl⟩))

theorem stuff_bounds {x y t : List ℕ} (ht : t ∈ stuff x y) :
    t.sum = x.sum + y.sum ∧ (t.length < x.length + y.length ∨
      t.length = x.length + y.length ∧ Mix x y t) := by
  induction x generalizing y t with
  | nil =>
    simp only [stuff,List.mem_singleton] at ht
    subst t
    simp [mix_empty_left]
  | cons a x ihx =>
    induction y generalizing t with
    | nil =>
      simp only [stuff,stuffStep,List.mem_singleton] at ht
      subst t
      simp [mix_empty_right]
    | cons b y ihy =>
      rcases stuff_cons_mem.mp ht with (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩) | ⟨s,hs,rfl⟩
      · obtain ⟨he,hl⟩ := ihx hs
        simp only [List.sum_cons,List.length_cons] at he hl ⊢
        refine ⟨by omega,?_⟩
        rcases hl with hl | ⟨hl,hm⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega,Mix.left a hm⟩
      · obtain ⟨he,hl⟩ := ihy hs
        simp only [List.sum_cons,List.length_cons] at he hl ⊢
        refine ⟨by omega,?_⟩
        rcases hl with hl | ⟨hl,hm⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega,Mix.right b hm⟩
      · obtain ⟨he,hl⟩ := ihx hs
        simp only [List.sum_cons,List.length_cons]
        exact ⟨by omega,Or.inl (by omega)⟩

private theorem stuff_pos {x y t : List ℕ}
    (hx : ∀ i ∈ x, 0 < i) (hy : ∀ i ∈ y, 0 < i) (ht : t ∈ stuff x y) :
    ∀ i ∈ t, 0 < i := by
  induction x generalizing y t with
  | nil =>
    simp only [stuff,List.mem_singleton] at ht
    exact ht.symm ▸ hy
  | cons a x ihx =>
    induction y generalizing t with
    | nil =>
      simp only [stuff,stuffStep,List.mem_singleton] at ht
      exact ht.symm ▸ hx
    | cons b y ihy =>
      obtain ⟨ha,hx'⟩ := List.forall_mem_cons.mp hx
      obtain ⟨hb,hy'⟩ := List.forall_mem_cons.mp hy
      rcases stuff_cons_mem.mp ht with (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩) | ⟨s,hs,rfl⟩
      · exact List.forall_mem_cons.mpr ⟨ha,ihx hx' hy hs⟩
      · exact List.forall_mem_cons.mpr ⟨hb,ihy hy' hs⟩
      · exact List.forall_mem_cons.mpr ⟨by omega,ihx hx' hy' hs⟩

theorem stuff_adm {x y t : List ℕ} (hx : Adm x) (hy : Adm y)
    (ht : t ∈ stuff x y) : Adm t := by
  refine ⟨stuff_pos hx.1 hy.1 ht,?_⟩
  rintro i u rfl
  cases x with
  | nil =>
    simp only [stuff,List.mem_singleton] at ht
    exact hy.2 i u ht.symm
  | cons a x =>
    cases y with
    | nil =>
      simp only [stuff,stuffStep,List.mem_singleton] at ht
      exact hx.2 i u ht.symm
    | cons b y =>
      have ha := hx.2 _ _ rfl
      have hb := hy.2 _ _ rfl
      rcases stuff_cons_mem.mp ht with (⟨_,_,h⟩ | ⟨_,_,h⟩) | ⟨_,_,h⟩ <;>
        rw [← (List.cons.inj h).1] <;> omega

end PeriodFactor.Harmonic
