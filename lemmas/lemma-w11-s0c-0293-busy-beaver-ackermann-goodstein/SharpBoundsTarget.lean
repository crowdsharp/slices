import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0293-busy-beaver-ackermann-goodstein`) feeding `summit-busy-beaver-ackermann-goodstein` (Busy Beaver BB(1..5), Ackermann & Goodstein Computability Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (36, 8)) -/
def w11_s0c_0293_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (36 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (44 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (288 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0293_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith [(h i).1, (h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
