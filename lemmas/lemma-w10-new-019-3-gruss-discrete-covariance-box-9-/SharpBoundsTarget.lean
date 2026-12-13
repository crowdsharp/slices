import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_019_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_019_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-019-3-gruss-discrete-covariance-box-9-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-019-3-gruss-discrete-covariance-box-9- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-019-3-gruss-discrete-covariance-box-9-`) feeding `summit-w10-gruss-discrete-covariance-box-9-11` (Grüss All-n Discrete Covariance Theorem on Box [0, 9] × [0, 11]):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (41, 16)) -/
def w10_new_019_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((57 : ℝ)) * ((41 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (16 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((41 : ℝ) * u i + (16 : ℝ) * v i) ^ 2) =
      (656 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

theorem target_lemma : w10_new_019_3_spec := by
  intro d u v
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
