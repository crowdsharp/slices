import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- log₂(n!) Monotonicity -/
noncomputable def lemma_w13_sort_lb_mono_spec : Prop :=
  ∀ n : ℕ, Real.log ((Nat.factorial n) : ℝ) / Real.log 2 ≤ Real.log ((Nat.factorial (n + 1)) : ℝ) / Real.log 2

theorem target_lemma : lemma_w13_sort_lb_mono_spec := by
  unfold lemma_w13_sort_lb_mono_spec
  intro n
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
  exact_mod_cast Nat.factorial_le (Nat.le_succ n)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
