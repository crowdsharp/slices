/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_059_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_059_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-059-3-kalman-blue-three-sensor-precisi`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-059-3-kalman-blue-three-sensor-precisi/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-059-3-kalman-blue-three-sensor-precisi`) feeding `summit-w10-kalman-blue-three-sensor-precision-9-10-11` (Gauss–Markov–Kalman Exact Three-Sensor Inverse-Variance Fusion Theorem (9, 10, 11)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 38, Shift m = 19) -/
def w10_new_059_3_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (38 : ℝ) * (∑ i : Fin n, (a i + (19 : ℝ))) ^ 2 ≤
      (38 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (19 : ℝ)) ^ 2)

theorem target_lemma : w10_new_059_3_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
    (fun _ => 1) (fun i => a i + 19)
  have hs : (∑ i : Fin n, (a i + 19)) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, (a i + 19) ^ 2) := by
    simpa using h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 38 by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
