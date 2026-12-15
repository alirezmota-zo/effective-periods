import PaperCore

/-! The two questions in Goel, Open Question 7.3 (v1, p. 29), for the
ring of effective numerical periods defined in PeriodFactor.Numbers. -/
namespace NumericalBridge
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence Groups Upstream

def AtomicPeriods : Prop :=
  ∀ a : P, a ≠ 0 → ¬ IsUnit a →
    ∃ l : List P, l.prod = a ∧ ∀ b ∈ l, Irreducible b

def Question73 : Prop :=
  AtomicPeriods ∧ Irreducible logTwo ∧ Irreducible zetaThree

theorem atomic_of_bounded (h : BoundedPeriods) : AtomicPeriods := by
  obtain ⟨_,H⟩ := h
  intro a ha hn
  obtain ⟨l,hl,hi,_⟩ := (H a ha).2 hn
  exact ⟨l,hl,hi⟩

theorem answer_of_paper (h : Paper) : Question73 := by
  obtain ⟨hT,_,_,hB,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hz,_,hl,_⟩ := hT
  exact ⟨atomic_of_bounded hB,hl.irreducible,hz.irreducible⟩

theorem answer_of_finite_source (h : HasFiniteSource) : Question73 :=
  answer_of_paper (paper_of_finite_source h)

theorem answer_of_core_paths {p : RSys.Pred qbar HT} (h : Core p) (paths : PathsIn p) :
    Question73 := answer_of_paper (paper_of_core_paths h paths)

end NumericalBridge
#print NumericalBridge.Question73
#print NumericalBridge.AtomicPeriods
#check @NumericalBridge.answer_of_core_paths
#print axioms NumericalBridge.answer_of_paper
#print axioms NumericalBridge.answer_of_finite_source
#print axioms NumericalBridge.answer_of_core_paths
