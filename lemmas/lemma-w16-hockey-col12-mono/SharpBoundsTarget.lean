import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Col 12 Monotonicity -/
noncomputable def lemma_w16_hockey_col12_mono_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 12 n, ((Nat.choose k 12) : ℝ) ≤ ∑ k ∈ Finset.Icc 12 (n + 1), ((Nat.choose k 12) : ℝ)

theorem target_lemma : lemma_w16_hockey_col12_mono_spec := by
  intro n
  simp only [← Nat.cast_sum, Nat.sum_Icc_choose]
  exact_mod_cast Nat.choose_le_succ (n+1) (12+1)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
