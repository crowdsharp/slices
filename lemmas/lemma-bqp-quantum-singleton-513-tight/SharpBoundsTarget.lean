import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

/-!
# Quantum Singleton Bound Tightness for the [[5, 1, 3]] Perfect Code
CrowdSharp Structural Lemma `lemma-bqp-quantum-singleton-513-tight` (BQP & Quantum Complexity — `summit-qma-qpcp-qip-fault-tolerance`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-quantum-singleton-513-tight`. -/
def bqp_quantum_singleton_513_tight : Prop :=
  (5 - 1 = 2 * (3 - 1)) ∧ (∀ n : ℕ, n < 5 → n - 1 < 2 * (3 - 1))

theorem target_lemma : bqp_quantum_singleton_513_tight := by
  constructor
  · norm_num
  · intro n hn
    omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
