import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Threshold Verification: p = 4n / e Lies in (0, 1] Whenever e ≥ 4n > 0 (`lemma-crossing-optimal-threshold-4n`):
    Verifies that the optimal vertex-retention probability p = 4n/e is a valid probability in (0, 1]. -/
def lemma_crossing_optimal_threshold_4n_spec : Prop :=
  ∀ (n e : ℝ), 0 < n → 4 * n ≤ e → 0 < 4 * n / e ∧ 4 * n / e ≤ 1

theorem target_lemma : lemma_crossing_optimal_threshold_4n_spec := by
  intro n e hn he
  have ep : 0 < e := by linarith
  exact ⟨by positivity, (div_le_one ep).2 he⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
