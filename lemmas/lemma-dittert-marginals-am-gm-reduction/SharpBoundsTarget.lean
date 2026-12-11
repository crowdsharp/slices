import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Dittert Row & Column Product AM–GM Ceiling (r_i ≥ 0 & ∑_{i=1}^n r_i = n ⟹ ∏_{i=1}^n r_i ≤ 1) (`lemma-dittert-marginals-am-gm-reduction`): Proves by AM–GM that both marginal products ∏ r_i and ∏ c_j in Dittert's functional are bounded above by 1 on the mass-n nonnegative simplex (with equality iff A is doubly stochastic, immediately reducing Dittert to Van der Waerden whenever per(A) ≥ n!/nⁿ). -/
def lemma_dittert_marginals_am_gm_reduction_spec : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ r : Fin n → ℝ,
      (∀ i : Fin n, 0 ≤ r i) →
      (∑ i : Fin n, r i = (n : ℝ)) →
      (∏ i : Fin n, r i) ≤ 1

theorem target_lemma : lemma_dittert_marginals_am_gm_reduction_spec := by
  intro n _ r nn total
  calc
    _ ≤ ∏ i,Real.exp (r i-1) := Finset.prod_le_prod₀ (fun i _ => nn i) (fun i _ => by linarith [Real.add_one_le_exp (r i-1)])
    _ = _ := by rw [← Real.exp_sum,Finset.sum_sub_distrib,total]; simp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
