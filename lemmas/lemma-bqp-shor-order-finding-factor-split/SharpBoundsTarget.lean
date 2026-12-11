import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Shor Order-Finding Algebraic Split: N | (a^{r/2} - 1)(a^{r/2} + 1)
CrowdSharp Structural Lemma `lemma-bqp-shor-order-finding-factor-split` (BQP & Quantum Complexity — `summit-bqp-vs-ph-quantum-advantage`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-shor-order-finding-factor-split`. -/
def bqp_shor_order_finding_factor_split : Prop :=
  ∀ x N : ℤ, N ∣ (x ^ 2 - 1) → N ∣ ((x - 1) * (x + 1))

theorem target_lemma : bqp_shor_order_finding_factor_split := by
  intro x N h
  convert h using 1 <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
