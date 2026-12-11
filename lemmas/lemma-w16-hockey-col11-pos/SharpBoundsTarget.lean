import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Col 11 > 0 -/
noncomputable def lemma_w16_hockey_col11_pos_spec : Prop :=
  ∀ n : ℕ, 11 ≤ n → 0 < ∑ k ∈ Finset.Icc 11 n, ((Nat.choose k 11) : ℝ)

theorem target_lemma : lemma_w16_hockey_col11_pos_spec := by
  intro n hn
  simp only [← Nat.cast_sum, Nat.sum_Icc_choose]
  have hp : 0 < (n+1).choose (11+1) := Nat.choose_pos (by omega)
  exact_mod_cast hp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
