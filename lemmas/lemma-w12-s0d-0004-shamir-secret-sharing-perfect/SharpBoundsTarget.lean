/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0004_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0004_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0004-shamir-secret-sharing-perfect`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0004-shamir-secret-sharing-perfect/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0004-shamir-secret-sharing-perfect`) feeding `summit-shamir-secret-sharing-perfect` (Shamir (t, n)-Threshold Secret Sharing Perfect Secrecy & Unique Reconstruction):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (5/7, 2/7)) -/
def w12_s0d_0004_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((5 : ℝ) / (7 : ℝ)) * (u i) ^ 2 + ((2 : ℝ) / (7 : ℝ)) * (v i) ^ 2 -
      (((5 : ℝ) / (7 : ℝ)) * u i + ((2 : ℝ) / (7 : ℝ)) * v i) ^ 2)) =
      ((10 : ℝ) / (49 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0004_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
