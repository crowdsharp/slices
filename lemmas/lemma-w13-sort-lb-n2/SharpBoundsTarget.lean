import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- log₂(2!) = 1 -/
noncomputable def lemma_w13_sort_lb_n2_spec : Prop :=
  Real.log ((Nat.factorial 2) : ℝ) / Real.log 2 = 1

theorem target_lemma : lemma_w13_sort_lb_n2_spec := by
  unfold lemma_w13_sort_lb_n2_spec
  change Real.log 2 / Real.log 2 = 1
  exact div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
