import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Hadamard Gate Involution H² = I (Algebraic Core of Fourier Sampling)
CrowdSharp Structural Lemma `lemma-bqp-hadamard-involutive-2x2` (BQP & Quantum Complexity — `summit-bqp-vs-ph-quantum-advantage`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-hadamard-involutive-2x2`. -/
def bqp_hadamard_involutive_2x2 : Prop :=
  ∀ a b : ℝ,
    ((a + b) + (a - b)) / 2 = a ∧ ((a + b) - (a - b)) / 2 = b

theorem target_lemma : bqp_hadamard_involutive_2x2 := by
  intro a b
  constructor <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
