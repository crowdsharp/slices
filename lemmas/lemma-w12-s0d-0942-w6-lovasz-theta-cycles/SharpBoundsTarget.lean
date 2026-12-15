import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0942_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0942_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0942-w6-lovasz-theta-cycles`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0942-w6-lovasz-theta-cycles/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0942-w6-lovasz-theta-cycles`) feeding `summit-w6-lovasz-theta-cycles` (Lovász Theta Function ϑ(C_{2k+1}) & Odd-Cycle Shannon Capacity Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (41/65, 24/65)) -/
def w12_s0d_0942_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((41 : ℝ) / (65 : ℝ)) * (u i) ^ 2 + ((24 : ℝ) / (65 : ℝ)) * (v i) ^ 2 -
      (((41 : ℝ) / (65 : ℝ)) * u i + ((24 : ℝ) / (65 : ℝ)) * v i) ^ 2)) =
      ((984 : ℝ) / (4225 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0942_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
