import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0697_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0697_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0697-randomized-verification-pcp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0697-randomized-verification-pcp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0697-randomized-verification-pcp`) feeding `summit-randomized-verification-pcp` (Randomized Verification & PCP Soundness Summit (Freivalds, Schwartz–Zippel & Håstad)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (42/60, 18/60)) -/
def w12_s0d_0697_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((42 : ℝ) / (60 : ℝ)) * (u i) ^ 2 + ((18 : ℝ) / (60 : ℝ)) * (v i) ^ 2 -
      (((42 : ℝ) / (60 : ℝ)) * u i + ((18 : ℝ) / (60 : ℝ)) * v i) ^ 2)) =
      ((756 : ℝ) / (3600 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0697_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
