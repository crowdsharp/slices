import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Col 11 Closed Form -/
noncomputable def lemma_w16_hockey_col11_closed_spec : Prop :=
  ∀ n : ℕ, 11 ≤ n → ∑ k ∈ Finset.Icc 11 n, ((Nat.choose k 11) : ℝ) = ((Nat.choose (n + 1) (11 + 1)) : ℝ)

theorem target_lemma : lemma_w16_hockey_col11_closed_spec := by
  intro n _
  simp only [← Nat.cast_sum, Nat.sum_Icc_choose]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
