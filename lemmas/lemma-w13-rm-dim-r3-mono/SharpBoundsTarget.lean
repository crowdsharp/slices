import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- dim RM(3, m) Monotonicity -/
noncomputable def lemma_w13_rm_dim_r3_mono_spec : Prop :=
  ∀ n : ℕ, (∑ i ∈ Finset.range (3 + 1), ((Nat.choose n i) : ℝ)) ≤ ∑ i ∈ Finset.range (3 + 1), ((Nat.choose (n + 1) i) : ℝ)

theorem target_lemma : lemma_w13_rm_dim_r3_mono_spec := by
  intro n
  apply Finset.sum_le_sum
  intro i _
  exact_mod_cast Nat.choose_le_succ n i

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
