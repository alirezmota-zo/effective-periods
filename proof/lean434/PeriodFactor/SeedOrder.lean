import PeriodFactor.FrameOrder

/-!
# Five numerical tests for the seed filtration

The logarithms occupy one stage. Each of the four distinguished words
then occupies a singleton stage, so independence in the quotient is precisely
nonmembership in the algebra already generated.
-/
noncomputable section
namespace PeriodFactor.Numbers.GeneratingFrame
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

variable (G : GeneratingFrame)

def seedLayer : ℕ → Set ℂ
  | 0 => G.L
  | 1 => {(zetaThree : ℂ)}
  | 2 => {(zeta32 : ℂ)}
  | 3 => {(zeta322 : ℂ)}
  | 4 => {(zeta332 : ℂ)}
  | _ + 5 => ∅

/-- Algebra present just before the corresponding layer is added. -/
def before : ℕ → Subalgebra k ℂ
  | 0 => Algebra.adjoin k {(tau : ℂ)}
  | n + 1 => Algebra.adjoin k (G.seedLayer n ∪ (before n : Set ℂ))

theorem before_zero : G.before 0 = Algebra.adjoin k {(tau : ℂ)} := rfl
theorem before_one : G.before 1 = Algebra.adjoin k (G.L ∪ (G.before 0 : Set ℂ)) := rfl
theorem before_two :
    G.before 2 = Algebra.adjoin k (insert (zetaThree : ℂ) (G.before 1 : Set ℂ)) := rfl
theorem before_three :
    G.before 3 = Algebra.adjoin k (insert (zeta32 : ℂ) (G.before 2 : Set ℂ)) := rfl
theorem before_four :
    G.before 4 = Algebra.adjoin k (insert (zeta322 : ℂ) (G.before 3 : Set ℂ)) := rfl
theorem before_five :
    G.before 5 = Algebra.adjoin k (insert (zeta332 : ℂ) (G.before 4 : Set ℂ)) := rfl

theorem before_add_five (n : ℕ) : G.before (n+5) = G.before 5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Algebra.adjoin k (∅ ∪ (G.before (n+5) : Set ℂ)) = _
    rw [Set.empty_union,Algebra.adjoin_eq,ih]

theorem before_mono : Monotone G.before := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact Algebra.subset_adjoin (Or.inr hx)

theorem seedLayer_sub (n : ℕ) : G.seedLayer n ⊆ G.seed := by
  rcases n with _|_|_|_|_|n
  · exact Set.subset_union_left
  · exact Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl))
  · exact Set.singleton_subset_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Set.singleton_subset_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Set.singleton_subset_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Set.empty_subset _

theorem before_bound (n : ℕ) :
    G.before n ≤ Algebra.adjoin k (insert (tau : ℂ) G.seed) := by
  induction n with
  | zero => exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  | succ n ih =>
    refine Algebra.adjoin_le (Set.union_subset ?_ ih)
    exact fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ (G.seedLayer_sub n hx))

theorem seedLayer_exists (j : ↥G.seed) : ∃ n, j.val ∈ G.seedLayer n := by
  rcases j.property with h | h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩

def seedRank (j : ↥G.seed) : ℕ := (G.seedLayer_exists j).choose

theorem seedRank_mem (j : ↥G.seed) : j.val ∈ G.seedLayer (G.seedRank j) :=
  (G.seedLayer_exists j).choose_spec

theorem seedRank_earlier (j : ↥G.seed) (t : ℕ) (h : G.seedRank j < t) :
    j.val ∈ G.before t :=
  G.before_mono (Nat.succ_le_of_lt h) (Algebra.subset_adjoin (Or.inl (G.seedRank_mem j)))

private theorem singleton_indep {S : Subalgebra k ℂ} {x : ℂ} (hx : x ∉ S) :
    LinearIndepOn k S.toSubmodule.mkQ {x} :=
  LinearIndepOn.singleton (fun h => hx ((Submodule.Quotient.mk_eq_zero _).mp h))

def seed_order
    (h0 : LinearIndependent k (fun x : ↥G.L => (G.before 0).toSubmodule.mkQ (x : ℂ)))
    (h1 : (zetaThree : ℂ) ∉ G.before 1)
    (h2 : (zeta32 : ℂ) ∉ G.before 2)
    (h3 : (zeta322 : ℂ) ∉ G.before 3)
    (h4 : (zeta332 : ℂ) ∉ G.before 4) : G.SeedOrder where
  u := G.seedRank
  S0 := G.before
  mono0 := G.before_mono
  bound := G.before_bound
  earlier0 := G.seedRank_earlier
  indep0 n := by
    have hi : LinearIndepOn k (G.before n).toSubmodule.mkQ (G.seedLayer n) := by
      rcases n with _|_|_|_|_|n
      · exact h0
      · exact singleton_indep h1
      · exact singleton_indep h2
      · exact singleton_indep h3
      · exact singleton_indep h4
      · exact linearIndepOn_empty _ _
    let f : {j // G.seedRank j = n} → ↥(G.seedLayer n) :=
      fun j => ⟨j.val.val, Eq.mp (congrArg (fun t => j.val.val ∈ G.seedLayer t) j.property)
        (G.seedRank_mem j.val)⟩
    have hf : Function.Injective f := fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun x : ↥(G.seedLayer n) => x.val) e))
    exact hi.linearIndependent.comp f hf

end PeriodFactor.Numbers.GeneratingFrame
