import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0263-lie-algebra-jacobi-sl2`) feeding `summit-lie-algebra-jacobi-sl2` (Lie Algebra Foundations Summit (gl₂ & so(3) Jacobi, Chevalley sl₂ & Tracelessness)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (6, 8)) -/
def w11_s0c_0263_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (6 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (14 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (48 : ℝ) * (∑ i : Fin n, (eL i + eR i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0263_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(h i).1,(h i).2]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
