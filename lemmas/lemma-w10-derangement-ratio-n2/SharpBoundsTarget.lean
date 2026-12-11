import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Derangement Probability at n = 2 Equals 1/2. -/
noncomputable def lemma_w10_derangement_ratio_n2_spec : Prop :=
  ∑ k ∈ Finset.range 3, ((-1 : ℝ) ^ k) / ((Nat.factorial k : ℕ) : ℝ) = 1 / 2

theorem target_lemma : lemma_w10_derangement_ratio_n2_spec := by
  norm_num [lemma_w10_derangement_ratio_n2_spec, Finset.sum_range_succ]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
