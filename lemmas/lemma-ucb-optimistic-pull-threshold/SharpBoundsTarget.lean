import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- UCB1 Optimistic Selection Confidence-Width Doubling Lemma (Δ_i ≤ 2 r_i) (`lemma-ucb-optimistic-pull-threshold`): Proves that under clean concentration events, UCB can only pick suboptimal arm i over optimal arm * when arm i's confidence radius r_i is at least Δ_i / 2. -/
def lemma_ucb_optimistic_pull_threshold_spec : Prop :=
  ∀ (mu_i mu_star hat_i hat_star r_i r_star : ℝ),
    |hat_i - mu_i| ≤ r_i →
    |hat_star - mu_star| ≤ r_star →
    hat_star + r_star ≤ hat_i + r_i →
    mu_star - mu_i ≤ 2 * r_i

private theorem optimistic (a b v w r s : ℝ)
    (ha : |v-a|≤r) (hb : |w-b|≤s) (hw : w+s≤v+r) : b-a≤2*r := by
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1,hw]

theorem target_lemma : lemma_ucb_optimistic_pull_threshold_spec := by
  exact optimistic

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
