import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_123_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_123_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-123-2-blind-deconvolution-phase-retrie`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-123-2-blind-deconvolution-phase-retrie/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-123-2-blind-deconvolution-phase-retrie`) feeding `summit-w11-blind-deconvolution-phase-retrieval-wirtinger-frontier` (Nonconvex Phase-Retrieval Sample-Complexity Oversampling Ratio Frontier):
    Parametric Fenchel Quadratic Completion-of-Square Lower Envelope (Curvature 34, Coupling 18) -/
def w11_new_123_2_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    0 ≤ (34 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (18 : ℝ) * (∑ i : Fin d, u i * v i) +
      ((324 : ℝ) / (136 : ℝ)) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w11_new_123_2_spec := by
  intro d u v
  have hsum : 0 ≤ ∑ i : Fin d, (34 : ℝ) * (u i + (18 : ℝ) / (2*34) * v i)^2 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have heq : (∑ i : Fin d, (34 : ℝ) * (u i + (18 : ℝ) / (2*34) * v i)^2) =
      ∑ i : Fin d, ((34 : ℝ) * (u i)^2 + (18 : ℝ) * (u i*v i) + ((324 : ℝ) / 136) * (v i)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at hsum
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
