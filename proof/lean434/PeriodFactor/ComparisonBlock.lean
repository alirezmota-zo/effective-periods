import PeriodFactor.ComparisonWords
import PeriodFactor.WeightLayers
import PeriodFactor.Ternary

/-!
# From finite right actions on entries to comparisons on periods

The words can be tested in a different group for each finite block.
It suffices to specify the action of single letters on individual entries.
-/
noncomputable section
namespace PeriodFactor.Numbers.HodgeWords
open FiniteMotion Galois MvPolynomial

variable {I : Type} {H : I → HPath} {dir : Γ → I} {label : I → Γ}

def letterEnd (H : I → HPath) (x : Letter I) : P →ₐ[k] P :=
  (Polynomial.eval₂AlgHom (AlgHom.id k P) (algebraMap k P (x.2 : k))
      (fun _ => Commute.all _ _)).comp (H x.1)

def wordEnd (H : I → HPath) : List (Letter I) → P →ₐ[k] P
  | [] => AlgHom.id k P
  | s :: l => (letterEnd H s).comp (wordEnd H l)

theorem wordEnd_apply (l : List (Letter I)) (a : P) : wordEnd H l a = act H l a := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [wordEnd,AlgHom.comp_apply,ih]; rfl

structure ComparisonBlock (H : I → HPath) (dir : Γ → I) (label : I → Γ) where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  G : Type
  [group : Group G]
  U : Subgroup G
  val : Letter I → G
  inv : ∀ (i : I) (c : kˣ), val (i,c⁻¹) = (val (i,c))⁻¹
  conj : ∀ x ∈ Set.range val, ∀ g : G, g*x*g⁻¹ ∈ Set.range val
  pure : ∀ x : G, ∃ y ∈ Subgroup.closure (Set.range val), y⁻¹ * x ∈ U
  weight : ∃ t : G, ∀ w, w⁻¹ * t ∈ U → Layers w U
  same : ∀ i, ∃ x : G, val (dbl i) = x * val (dbl (dir (label i))) * x⁻¹
  paired : ∀ g h l : AutK, Abelianization.of
    (val (dbl (dir (embed (g*h)))) * val (dbl (dir (embed (g*conjK*h))))) =
    Abelianization.of
    (val (dbl (dir (embed (g*l)))) * val (dbl (dir (embed (g*conjK*l)))))
  B : Matrix ix ix P
  unit : IsUnit (B.map P.val)
  ρ : G →* Matrix ix ix k
  action : ∀ s : Letter I, B.map (letterEnd H s) = B * (ρ (val s)).map (algebraMap k P)
  ratios : ∀ Q R : Matrix ix ix k, Point (flat (B.map P.val)) (flat Q) →
    Point (flat (B.map P.val)) (flat R) → IsUnit Q → IsUnit R → ∃ g : G, ρ g = Q⁻¹ * R

attribute [instance] ComparisonBlock.fin ComparisonBlock.dec ComparisonBlock.group

namespace ComparisonBlock
variable (D : ComparisonBlock H dir label)

abbrev Expr := MvPolynomial (D.ix × D.ix) k

def atBase (p : D.Expr) : P := aeval (flat D.B) p

theorem moves (l : List (Letter I)) :
    D.B.map (wordEnd H l) = D.B * (D.ρ (l.map D.val).prod).map (algebraMap k P) := by
  induction l with
  | nil => simp [wordEnd,Matrix.map_one]
  | cons s l ih =>
    have e : D.B.map (wordEnd H (s::l)) = (D.B.map (wordEnd H l)).map (letterEnd H s) := rfl
    rw [e,ih,Matrix.map_mul,D.action,List.map_cons,List.prod_cons,map_mul,Matrix.map_mul,
      Matrix.mul_assoc]
    have hm (M : Matrix D.ix D.ix k) :
        (M.map (algebraMap k P)).map (letterEnd H s) = M.map (algebraMap k P) := by
      apply Matrix.ext
      intro i j
      exact (letterEnd H s).commutes (M i j)
    rw [hm]

theorem act_base (l : List (Letter I)) (p : D.Expr) :
    act H l (D.atBase p) =
      aeval (flat (D.B * (D.ρ (l.map D.val).prod).map (algebraMap k P))) p := by
  rw [← wordEnd_apply,atBase,comp_aeval_apply,← D.moves l]
  rfl

def quotient (p : D.Expr) : WordQuotient H (D.atBase p) D.G where
  val := D.val
  inv := D.inv
  generate := generates_of_layers D.conj D.pure D.weight
  descends := by
    intro l r e
    rw [D.act_base,D.act_base,e]

theorem at_complex (p : D.Expr) :
    (D.atBase p : ℂ) = aeval (flat (D.B.map P.val)) p := by
  change P.val (aeval (flat D.B) p) = _
  rw [comp_aeval_apply]
  rfl

theorem act_complex (l : List (Letter I)) (p : D.Expr) :
    (act H l (D.atBase p) : ℂ) =
      aeval (flat (D.B.map P.val * (D.ρ (l.map D.val).prod).map (algebraMap k ℂ))) p := by
  rw [D.act_base]
  change P.val (aeval _ p) = _
  rw [comp_aeval_apply]
  have eq (M : Matrix D.ix D.ix k) :
      (D.B * M.map (algebraMap k P)).map P.val = D.B.map P.val * M.map (algebraMap k ℂ) := by
    rw [Matrix.map_mul]
    rfl
  rw [← eq]
  rfl

end ComparisonBlock

def Blocks (H : I → HPath) (dir : Γ → I) (label : I → Γ) : Prop :=
  ∀ a b : P, ∃ (D : ComparisonBlock H dir label) (p q : D.Expr), D.atBase p = a ∧ D.atBase q = b

namespace Blocks
variable (h : Blocks H dir label)
include h

theorem same (i : I) : Compare H [i] [dir (label i)] := by
  apply compare_of_abelianization
  intro a
  obtain ⟨D,p,_,rfl,_⟩ := h a a
  refine ⟨D.G,D.group,D.quotient p,?_⟩
  obtain ⟨x,e⟩ := D.same i
  simp only [WordQuotient.word,ComparisonBlock.quotient,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,e,map_mul,map_inv]
  rw [mul_comm (Abelianization.of x),mul_assoc,mul_inv_cancel,mul_one]

theorem paired (g u v : AutK) : Compare H [dir (embed (g*u)),dir (embed (g*conjK*u))]
    [dir (embed (g*v)),dir (embed (g*conjK*v))] := by
  apply compare_of_abelianization
  intro a
  obtain ⟨D,p,_,rfl,_⟩ := h a a
  refine ⟨D.G,D.group,D.quotient p,?_⟩
  simp only [WordQuotient.word,ComparisonBlock.quotient,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]
  exact D.paired g u v

end Blocks
end PeriodFactor.Numbers.HodgeWords
