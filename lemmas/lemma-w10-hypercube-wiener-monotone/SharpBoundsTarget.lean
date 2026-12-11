import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Hypercube Wiener Monotonicity W(Q_d) ≤ W(Q_{d+1}). -/
noncomputable def lemma_w10_hypercube_wiener_monotone_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → d * 2 ^ (2 * d - 2) ≤ (d + 1) * 2 ^ (2 * (d + 1) - 2)

theorem target_lemma : lemma_w10_hypercube_wiener_monotone_spec := by
  intro d _
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
