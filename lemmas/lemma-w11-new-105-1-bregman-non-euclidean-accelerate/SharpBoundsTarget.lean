import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_105_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_105_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-105-1-bregman-non-euclidean-accelerate`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-105-1-bregman-non-euclidean-accelerate/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-105-1-bregman-non-euclidean-accelerate`) feeding `summit-w11-bregman-non-euclidean-accelerated-mirror-frontier` (Optimal Non-Euclidean Bregman Smoothness & Accelerated Mirror-Descent Frontier):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 22, Coupling 17) -/
def w11_new_105_1_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (22 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (17 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((289 : ℝ) / (88 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_new_105_1_spec := by
  intro d u v
  have hsum : 0 ≤ ∑ i : Fin d, (22 : ℝ) * (u i + (17 : ℝ) / (2*22) * v i)^2 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have heq : (∑ i : Fin d, (22 : ℝ) * (u i + (17 : ℝ) / (2*22) * v i)^2) =
      ∑ i : Fin d, ((22 : ℝ) * (u i)^2 + (17 : ℝ) * (u i*v i) + ((289 : ℝ) / 88) * (v i)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at hsum
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
