import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Unit Hypercube Diagonal Length Equals √n (Tightness of Fritz John's Theorem)
CrowdSharp Structural Lemma `lemma-hdg-cube-diagonal-sqrt-n` (`summit-kls-bourgain-slicing-highdim`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-hdg-cube-diagonal-sqrt-n`. -/
def hdg_cube_diagonal_sqrt_n : Prop :=
  ∀ n : ℕ, (∑ _i : Fin n, (1 : ℝ) ^ 2) = (n : ℝ)

theorem target_lemma : hdg_cube_diagonal_sqrt_n := by
  intro n
  simp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
