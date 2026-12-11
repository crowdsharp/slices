import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- log₂(n!) ≥ 0 -/
noncomputable def lemma_w13_sort_lb_nonneg_spec : Prop :=
  ∀ n : ℕ, 0 ≤ Real.log ((Nat.factorial n) : ℝ) / Real.log 2

theorem target_lemma : lemma_w13_sort_lb_nonneg_spec := by
  unfold lemma_w13_sort_lb_nonneg_spec
  intro n
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
