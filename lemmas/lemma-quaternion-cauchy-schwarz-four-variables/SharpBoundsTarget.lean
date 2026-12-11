import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact 4D Cauchy–Schwarz Remainder Identity via Quaternion Vector Cross Components (`lemma-quaternion-cauchy-schwarz-four-variables`): Expresses the 4-variable Cauchy–Schwarz defect ‖a‖² ‖b‖² − ⟨a, b⟩² as a sum of THREE (rather than six!) squares by conjugating b in Euler's quaternion product. -/
def lemma_quaternion_cauchy_schwarz_four_variables_spec : Prop :=
  ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ),
    (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) -
      (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
      (a0 * b1 - a1 * b0 + a2 * b3 - a3 * b2) ^ 2 +
      (a0 * b2 - a2 * b0 + a3 * b1 - a1 * b3) ^ 2 +
      (a0 * b3 - a3 * b0 + a1 * b2 - a2 * b1) ^ 2


theorem target_lemma : lemma_quaternion_cauchy_schwarz_four_variables_spec := by
  intro a0 a1 a2 a3 b0 b1 b2 b3
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
