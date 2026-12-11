import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 3-Block Majority-Vote Failure Polynomial Shrinkage (3p² − 2p³ ≤ (3/4) p for p ∈ [0, 1/4]) (`lemma-majority-vote-3block-error-shrink`): When each mean block fails with probability p ≤ 1/4, a 3-block median fails with probability 3p²(1−p) + p³ = p²(3 − 2p) ≤ 11/64 < 3/16. -/
def lemma_majority_vote_3block_error_shrink_spec : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ (1 / 4 : ℝ) →
    3 * (p ^ 2) * (1 - p) + (p ^ 3) ≤ (11 / 64 : ℝ)

private theorem majorityTail {p : ℝ} (hp : 0≤p) (h : p≤1/4) :
    3*p^2*(1-p)+p^3≤5/32 := by
  have hq : 0≤5/8+p*(5/2-2*p) := add_nonneg (by norm_num) (mul_nonneg hp (by linarith))
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hq]

theorem target_lemma : lemma_majority_vote_3block_error_shrink_spec := by
  intro p hp h
  exact (majorityTail hp h).trans (by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
