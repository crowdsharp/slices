import Mathlib.Analysis.Complex.Exponential

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Discrete Grönwall Multiplicative & Exponential Inequality (`lemma-discrete-gronwall-product`): Standalone discrete Grönwall lemma for ODE/SDE numerical time-stepping and Bellman perturbation analysis. -/
def lemma_discrete_gronwall_product_spec : Prop :=
  ∀ (u a : ℕ → ℝ),
    0 ≤ u 0 →
    (∀ k : ℕ, 0 ≤ u k ∧ 0 ≤ a k ∧ u (k + 1) ≤ (1 + a k) * u k) →
    ∀ n : ℕ, u n ≤ u 0 * Real.exp (∑ k ∈ Finset.range n, a k)

theorem target_lemma : lemma_discrete_gronwall_product_spec := by
  intro u a hu H n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Real.exp_add,←mul_assoc]
    have step := (H n).2.2
    rw [mul_comm (1+a n)] at step
    exact step.trans (mul_le_mul ih (by simpa [add_comm] using Real.add_one_le_exp (a n)) (add_nonneg zero_le_one (H n).2.1) (mul_nonneg hu (Real.exp_pos _).le))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
