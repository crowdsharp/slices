import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- log₂(4!) > 4 -/
noncomputable def lemma_w13_sort_lb_n4_spec : Prop :=
  (4 : ℝ) < Real.log ((Nat.factorial 4) : ℝ) / Real.log 2

theorem target_lemma : lemma_w13_sort_lb_n4_spec := by
  unfold lemma_w13_sort_lb_n4_spec
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4 < ((Nat.factorial 4):ℝ) by norm_num [Nat.factorial])
  rw [Real.log_pow] at h
  exact h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
