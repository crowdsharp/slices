import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-095-1-cauchy-secular-quadratic-root-bo`) feeding `summit-w11-cauchy-secular-quadratic-root-bound-r6` (Cauchy–Descartes Exact Secular Root-Radius Envelope Theorem (Bound R* = 6)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (35, 16)) -/
def w11_new_095_1_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (35 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (16 : ℝ) * eR i) →
    (51 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (560 : ℝ) * (∑ i : Fin n, (eL i + eR i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_new_095_1_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(h i).1,(h i).2]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
