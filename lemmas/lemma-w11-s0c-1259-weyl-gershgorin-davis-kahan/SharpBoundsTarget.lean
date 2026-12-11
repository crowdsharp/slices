import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1259-weyl-gershgorin-davis-kahan`) feeding `summit-weyl-gershgorin-davis-kahan` (Gershgorin Circle Inclusion & Davis–Kahan Eigenvector sin-Θ Perturbation):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (13, 2)) -/
def w11_s0c_1259_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (13 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (2 : ℝ) * eR i) →
    (15 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (26 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_1259_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [(h i).1,(h i).2]

#print axioms target_lemma

end CrowdSharp.Lemmas
