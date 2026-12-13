/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1161_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1161_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1161-thompson-group-f-amenability`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1161-thompson-group-f-amenability/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1161-thompson-group-f-amenability`) feeding `summit-thompson-group-f-amenability` (Amenability of Thompson's Group F (Følner Sets vs. Non-Amenability)):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (15, 14)) -/
def w9_s0_1161_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((15 : ℝ) * u i + (14 : ℝ) * v i) ^ 2 + ((15 : ℝ) * u i - (14 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((225 : ℝ) * (u i) ^ 2 + (196 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_1161_spec := by
  intro d u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
