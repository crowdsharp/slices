import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-120-1-quantum-f-divergence-petz-data-p`) feeding `summit-w10-quantum-f-divergence-petz-data-processing-frontier` (Quantum Petz Rényi & Measured f-Divergence Strong Data-Processing Constant Frontier):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 14, Shift m = 24) -/
def w10_new_120_1_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (14 : ℝ) * (∑ i : Fin n, (a i + (24 : ℝ))) ^ 2 ≤
      (14 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (24 : ℝ)) ^ 2)

theorem target_lemma : w10_new_120_1_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => a i + 24) (fun _ => (1:ℝ))
  simp at h
  nlinarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
