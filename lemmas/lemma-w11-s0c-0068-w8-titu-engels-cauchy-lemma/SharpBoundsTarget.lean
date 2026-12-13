import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0068-w8-titu-engels-cauchy-lemma`) feeding `summit-w8-titu-engels-cauchy-lemma` (Titu's Lemma (Engel Form of Cauchy–Schwarz: ∑ a_i²/b_i ≥ (∑ a_i)² / ∑ b_i)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (26, 3)) -/
def w11_s0c_0068_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (26 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (3 : ℝ) * eR i) →
    (29 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (78 : ℝ) * (∑ i : Fin n, (eL i + eR i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0068_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(h i).1, (h i).2]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
