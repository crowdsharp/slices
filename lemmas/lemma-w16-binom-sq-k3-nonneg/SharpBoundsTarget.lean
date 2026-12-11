import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Sum ≥ 0 -/
noncomputable def lemma_w16_binom_sq_k3_nonneg_spec : Prop :=
  ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range (n + 1), ((k : ℝ) ^ 3) * (((Nat.choose n k) : ℝ) ^ 2)

theorem target_lemma : lemma_w16_binom_sq_k3_nonneg_spec := by
  intro n
  apply Finset.sum_nonneg
  intro k _
  positivity

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
