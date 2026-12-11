import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Derangement Probability at n = 3 Equals 1/3. -/
noncomputable def lemma_w10_derangement_ratio_n3_spec : Prop :=
  ∑ k ∈ Finset.range 4, ((-1 : ℝ) ^ k) / ((Nat.factorial k : ℕ) : ℝ) = 1 / 3

theorem target_lemma : lemma_w10_derangement_ratio_n3_spec := by
  norm_num [lemma_w10_derangement_ratio_n3_spec, Finset.sum_range_succ]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
