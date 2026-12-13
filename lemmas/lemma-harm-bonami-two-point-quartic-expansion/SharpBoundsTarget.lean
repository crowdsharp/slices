/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.harm_bonami_two_point_quartic_expansion : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : harm_bonami_two_point_quartic_expansion := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-harm-bonami-two-point-quartic-expansion`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-harm-bonami-two-point-quartic-expansion/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Two-Point Bonami Inequality Core: ∀ x : ℝ, ((1 + x/√3)⁴ + (1 − x/√3)⁴)/2 ≤ (1 + x²)²
CrowdSharp Structural Lemma `lemma-harm-bonami-two-point-quartic-expansion` (Harmonic Analysis & Kakeya — `summit-bonami-beckner-hypercontractivity`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-harm-bonami-two-point-quartic-expansion`. -/
def harm_bonami_two_point_quartic_expansion : Prop :=
  ∀ x : ℝ, 1 + 2 * x ^ 2 + (x ^ 4) / 9 ≤ (1 + x ^ 2) ^ 2

theorem target_lemma : harm_bonami_two_point_quartic_expansion := by
  intro x
  nlinarith only [sq_nonneg (x^2)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
