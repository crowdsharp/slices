import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0817_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0817_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0817-w1-pcp-approximation-fine-grained`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0817-w1-pcp-approximation-fine-grained/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0817-w1-pcp-approximation-fine-grained`) feeding `summit-w1-pcp-approximation-fine-grained` (PCP Soundness, SDP Approximation Ratios & Matrix-Multiplication ω Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (39/60, 21/60)) -/
def w12_s0d_0817_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((39 : ℝ) / (60 : ℝ)) * (u i) ^ 2 + ((21 : ℝ) / (60 : ℝ)) * (v i) ^ 2 -
      (((39 : ℝ) / (60 : ℝ)) * u i + ((21 : ℝ) / (60 : ℝ)) * v i) ^ 2)) =
      ((819 : ℝ) / (3600 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0817_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
