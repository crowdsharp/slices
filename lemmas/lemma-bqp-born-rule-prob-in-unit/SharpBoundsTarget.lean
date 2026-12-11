import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Born Rule Probability Validity: α² + β² = 1 ⇒ 0 ≤ α² ≤ 1
CrowdSharp Structural Lemma `lemma-bqp-born-rule-prob-in-unit` (BQP & Quantum Complexity — `summit-bqp-vs-ph-quantum-advantage`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-born-rule-prob-in-unit`. -/
def bqp_born_rule_prob_in_unit : Prop :=
  ∀ α β : ℝ, α ^ 2 + β ^ 2 = 1 → (0 ≤ α ^ 2 ∧ α ^ 2 ≤ 1) ∧ (0 ≤ β ^ 2 ∧ β ^ 2 ≤ 1)

theorem target_lemma : bqp_born_rule_prob_in_unit := by
  intro α β h
  have ha := sq_nonneg α
  have hb := sq_nonneg β
  exact ⟨⟨ha, by linarith only [h, hb]⟩, ⟨hb, by linarith only [h, ha]⟩⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
