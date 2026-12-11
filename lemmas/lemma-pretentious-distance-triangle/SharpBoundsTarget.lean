/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-pretentious-distance-triangle/ -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Pointwise chord-metric core of the pretentious distance triangle inequality for unit-disk complex numbers. -/
def pretentious_triangle_spec : Prop :=
  ∀ (u v w : ℂ), ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
    Real.sqrt (1 - (u * starRingEnd ℂ w).re) ≤
      Real.sqrt (1 - (u * starRingEnd ℂ v).re) + Real.sqrt (1 - (v * starRingEnd ℂ w).re)

private theorem chord (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.sqrt (1-(x * starRingEnd ℂ y).re) = ‖x-y‖/Real.sqrt 2 := by
  have h := Complex.normSq_sub x y
  simp only [Complex.normSq_eq_norm_sq,hx,hy] at h
  rw [show 1-(x * starRingEnd ℂ y).re = ‖x-y‖^2/2 by linarith,
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem target_lemma : pretentious_triangle_spec := by
  intro u v w hu hv hw
  rw [chord u w hu hw,chord u v hu hv,chord v w hv hw,← add_div]
  have h : ‖u-w‖ ≤ ‖u-v‖+‖v-w‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v w
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

#print axioms target_lemma

end CrowdSharp.Lemmas
