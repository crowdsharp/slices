/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_fw_curvature_step/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Frank–Wolfe Linear-Oracle Curvature Step Inequality (`lemma-fw-curvature-step`): Standalone one-step conditional-gradient descent lemma converting convexity + curvature C_f into a linear-quadratic suboptimality recurrence. -/
def lemma_fw_curvature_step_spec : Prop :=
  ∀ (f_xt f_next f_star lmo_gap γ C_f : ℝ),
    0 ≤ γ → γ ≤ 1 →
    lmo_gap ≤ f_star - f_xt →
    f_next ≤ f_xt + γ * lmo_gap + (γ ^ 2 / 2) * C_f →
    f_next - f_star ≤ (1 - γ) * (f_xt - f_star) + (γ ^ 2 / 2) * C_f

theorem target_lemma : lemma_fw_curvature_step_spec := by
  intro f_xt f_next f_star lmo_gap γ C_f hγ _ hg hn
  have he := mul_le_mul_of_nonneg_left hg hγ
  nlinarith only [he, hn]

#print axioms target_lemma

end CrowdSharp.Lemmas
