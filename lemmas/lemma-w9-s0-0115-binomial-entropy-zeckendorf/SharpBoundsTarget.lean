import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0115-binomial-entropy-zeckendorf`) feeding `summit-binomial-entropy-zeckendorf` (Vandermonde, Binomial Entropy, Lucas Parity & Zeckendorf):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 5, Multiplier m = 5) -/
def w9_s0_0115_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((5 : ℝ) * d i + (5 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((5 : ℝ) * d i + (5 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0115_spec := by
  intro n d
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1:ℝ)) (fun i => 5*d i+5)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
