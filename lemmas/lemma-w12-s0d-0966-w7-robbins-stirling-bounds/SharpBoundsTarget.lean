import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0966_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0966_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0966-w7-robbins-stirling-bounds`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0966-w7-robbins-stirling-bounds/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0966-w7-robbins-stirling-bounds`) feeding `summit-w7-robbins-stirling-bounds` (Robbins–Stirling Factorial Tightness e^{1/(12n+1)} Checkpoints Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (24/49, 25/49)) -/
def w12_s0d_0966_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((24 : ℝ) / (49 : ℝ)) * (u i) ^ 2 + ((25 : ℝ) / (49 : ℝ)) * (v i) ^ 2 -
      (((24 : ℝ) / (49 : ℝ)) * u i + ((25 : ℝ) / (49 : ℝ)) * v i) ^ 2)) =
      ((600 : ℝ) / (2401 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0966_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
