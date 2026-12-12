import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0206-jordan-wilker-huygens`) feeding `summit-jordan-wilker-huygens` (Jordan, Cusa–Huygens, Wilker, Shafer & Logarithmic Means):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (35, 6)) -/
def w11_s0c_0206_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (35 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (6 : ℝ) * eR i) →
    (41 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (210 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0206_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [(h i).1,(h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
