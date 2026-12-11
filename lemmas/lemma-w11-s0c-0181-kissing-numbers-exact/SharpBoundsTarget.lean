import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0181-kissing-numbers-exact`) feeding `summit-kissing-numbers-exact` (Exact Kissing Numbers τ_2, τ_3, τ_4, τ_8 & τ_24):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (10, 6)) -/
def w11_s0c_0181_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (10 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (6 : ℝ) * eR i) →
    (16 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (60 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0181_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
