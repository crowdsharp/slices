import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Col 12 ≥ 1 -/
noncomputable def lemma_w16_hockey_col12_ge_1_spec : Prop :=
  ∀ n : ℕ, 12 ≤ n → 1 ≤ ∑ k ∈ Finset.Icc 12 n, ((Nat.choose k 12) : ℝ)

theorem target_lemma : lemma_w16_hockey_col12_ge_1_spec := by
  intro n hn
  simp only [← Nat.cast_sum, Nat.sum_Icc_choose]
  have hp : 0 < (n+1).choose (12+1) := Nat.choose_pos (by omega)
  exact_mod_cast (show 1 ≤ (n+1).choose (12+1) by omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
