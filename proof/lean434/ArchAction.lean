import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
import Mathlib.LinearAlgebra.Dimension.Finite

namespace OAI.NumberTheory.Transcendence.Groups.MHS
variable {n : Type} [DecidableEq n] [Fintype n] (M : MHS n)

lemma finite_piece : {i | M.piece i ≠ ⊥}.Finite := M.opposed.finite_piece

end OAI.NumberTheory.Transcendence.Groups.MHS
