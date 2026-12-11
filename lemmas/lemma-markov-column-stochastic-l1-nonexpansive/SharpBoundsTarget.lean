import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Column-Stochastic Matrix ℓ₁ Non-Expansiveness (P ≥ 0 & ∑_i P_{ij} = 1 ⟹ ‖P z‖₁ ≤ ‖z‖₁) (`lemma-markov-column-stochastic-l1-nonexpansive`): Proves via triangle inequality and Fubini sum-swap that every column-stochastic transition matrix P is a contraction of norm ≤ 1 on (ℝⁿ, ‖·‖₁). -/
def lemma_markov_column_stochastic_l1_nonexpansive_spec : Prop :=
  ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ),
    (∀ i j : Fin n, 0 ≤ P i j) →
    (∀ j : Fin n, ∑ i : Fin n, P i j = 1) →
    (∑ i : Fin n, |∑ j : Fin n, P i j * z j|) ≤ (∑ j : Fin n, |z j|)

theorem target_lemma : lemma_markov_column_stochastic_l1_nonexpansive_spec := by
  intro n P z pos cols
  calc
    _ ≤ ∑ i,∑ j,|P i j*z j| := Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j, ∑ i,P i j*|z j| := by simp only [abs_mul,abs_of_nonneg (pos _ _)]; rw [Finset.sum_comm]
    _ = _ := by simp only [← Finset.sum_mul,cols,one_mul]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
