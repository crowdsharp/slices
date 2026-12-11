import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0089-collatz-dynamics`) feeding `summit-collatz-dynamics` (Collatz 3n + 1 Global Descent):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (4, 4)) -/
def w11_s0c_0089_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (4 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (4 : ℝ) * eR i) →
    (8 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (16 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0089_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl, hr⟩ := h i
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
