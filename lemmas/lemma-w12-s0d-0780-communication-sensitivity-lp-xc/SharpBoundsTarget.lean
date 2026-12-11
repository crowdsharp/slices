import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0780_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0780_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0780-communication-sensitivity-lp-xc`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0780-communication-sensitivity-lp-xc/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0780-communication-sensitivity-lp-xc`) feeding `summit-communication-sensitivity-lp-xc` (Karchmer–Wigderson, Huang Sensitivity, Barrington NC¹ & Rothvoß LP Extension Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (2/23, 21/23)) -/
def w12_s0d_0780_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((2 : ℝ) / (23 : ℝ)) * (u i) ^ 2 + ((21 : ℝ) / (23 : ℝ)) * (v i) ^ 2 -
      (((2 : ℝ) / (23 : ℝ)) * u i + ((21 : ℝ) / (23 : ℝ)) * v i) ^ 2)) =
      ((42 : ℝ) / (529 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0780_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
