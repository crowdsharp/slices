import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Simon Hidden-Period XOR Involution: (x ⊕ s) ⊕ s = x
CrowdSharp Structural Lemma `lemma-bqp-simon-xor-period-involution` (BQP & Quantum Complexity — `summit-bqp-vs-ph-quantum-advantage`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-simon-xor-period-involution`. -/
def bqp_simon_xor_period_involution : Prop :=
  ∀ (n : ℕ) (x s : Fin n → ZMod 2) (i : Fin n), (x i + s i) + s i = x i

theorem target_lemma : bqp_simon_xor_period_involution := by
  intro n x s i
  have hz : ∀ r : ZMod 2, r + r = 0 := by decide
  rw [add_assoc, hz (s i), add_zero]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
