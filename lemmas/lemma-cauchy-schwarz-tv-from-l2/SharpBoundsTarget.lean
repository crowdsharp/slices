/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_cauchy_schwarz_tv_from_l2/ -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Total-Variation to L₂ Distance Cauchy–Schwarz Bridge (TV² ≤ (M/4) ‖Q − U_M‖₂²) (`lemma-cauchy-schwarz-tv-from-l2`): Standalone Cauchy–Schwarz conversion from L₂ uniformity error to statistical total-variation distance. -/
def lemma_cauchy_schwarz_tv_from_l2_spec : Prop :=
  ∀ (M : ℕ) (Q : Fin M → ℝ),
    (((1 / 2 : ℝ) * ∑ y : Fin M, |Q y - (1 : ℝ) / (M : ℝ)|) ^ 2) ≤
      ((1 / 4 : ℝ) * (M : ℝ)) * (∑ y : Fin M, (Q y - (1 : ℝ) / (M : ℝ)) ^ 2)

private theorem tv_le (M : ℕ) (f : Fin M → ℝ) :
    (((1 / 2 : ℝ) * ∑ i : Fin M, |f i|) ^ 2) ≤
      ((1 / 4 : ℝ) * (M : ℝ)) * (∑ i : Fin M, (f i)^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M))) (f := fun i => |f i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
  nlinarith only [h]

theorem target_lemma : lemma_cauchy_schwarz_tv_from_l2_spec := by
  intro M Q
  exact tv_le M (fun i => Q i - (1 : ℝ) / M)

#print axioms target_lemma

end CrowdSharp.Lemmas
