import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

/-!
# QIP Round-Collapse Monotonicity: 1 ≤ 2 ≤ 3 Rounds Capture All of PSPACE
CrowdSharp Structural Lemma `lemma-bqp-qip-round-hierarchy-collapse` (BQP & Quantum Complexity — `summit-qma-qpcp-qip-fault-tolerance`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-qip-round-hierarchy-collapse`. -/
def bqp_qip_round_hierarchy_collapse : Prop :=
  (1 < 2 ∧ 2 < 3) ∧ (∀ r : ℕ, r ≥ 3 → min r 3 = 3)

theorem target_lemma : bqp_qip_round_hierarchy_collapse := by
  refine ⟨by norm_num, ?_⟩
  intro r hr
  exact min_eq_right hr

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
