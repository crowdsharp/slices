import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0019-w7-popoviciu-convexity-inequality`) feeding `summit-w7-popoviciu-convexity-inequality` (Popoviciu's Three-Point Convexity Inequality (f(x)+f(y)+f(z)+3f((x+y+z)/3) ≥ 2∑f((x+y)/2))):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (20, 2)) -/
def w11_s0c_0019_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (20 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (2 : ℝ) * eR i) →
    (22 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (40 : ℝ) * (∑ i : Fin n, (eL i + eR i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0019_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(h i).1,(h i).2]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
