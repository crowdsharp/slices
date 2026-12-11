import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Col 12 Base -/
noncomputable def lemma_w16_hockey_col12_base_spec : Prop :=
  ∑ k ∈ Finset.Icc 12 12, ((Nat.choose k 12) : ℝ) = 1

theorem target_lemma : lemma_w16_hockey_col12_base_spec := by
  simp [lemma_w16_hockey_col12_base_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
