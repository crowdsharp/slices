import Mathlib.Analysis.Complex.Exponential


namespace CrowdSharp.Lemmas

/-- Factorial Exponential Lower Bound: k^k / k! ≤ e^k -/
noncomputable def lemma_binomial_k_fact_exp_spec : Prop :=
  ∀ k : ℕ, ((k : ℝ) ^ k) / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ)

theorem target_lemma : lemma_binomial_k_fact_exp_spec := by
  intro k
  exact Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
