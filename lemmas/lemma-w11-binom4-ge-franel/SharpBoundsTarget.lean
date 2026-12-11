import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Fourth-Power Binomial Sum Dominates Franel b_n ≥ a_n. -/
noncomputable def lemma_w11_binom4_ge_franel_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 3 ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 4

theorem target_lemma : lemma_w11_binom4_ge_franel_spec := by
  intro n
  apply Finset.sum_le_sum
  intro k hk
  have h : 0 < n.choose k := Nat.choose_pos (by simpa using Finset.mem_range.mp hk)
  exact Nat.pow_le_pow_right h (by decide)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
