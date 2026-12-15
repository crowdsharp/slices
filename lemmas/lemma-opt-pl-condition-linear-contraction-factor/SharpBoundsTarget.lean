/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-pl-condition-linear-contraction-factor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-pl-condition-linear-contraction-factor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyak–Łojasiewicz Linear Convergence Step (½‖∇f(x)‖² ≥ μ(f(x) − f*) With Smooth Descent −1/(2L)‖∇f‖² Contracts Error by (1 − μ/L)!)
CrowdSharp Stage 0 structural lemma `lemma-opt-pl-condition-linear-contraction-factor` feeding `summit-convex-optimization-rates`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-pl-condition-linear-contraction-factor`. -/
def lemma_statement : Prop :=
  ∀ err g2 mu L : ℝ, 0 < mu → mu ≤ L → g2 ≥ 2 * mu * err → err - g2 / (2 * L) ≤ (1 - mu / L) * err

theorem target_lemma : lemma_statement := by
  intro err g2 μ L hμ hμL hg
  have hp : 0 < L := hμ.trans_le hμL
  calc
    _ ≤ err - (2 * μ * err) / (2 * L) :=
      sub_le_sub_left (div_le_div_of_nonneg_right hg (by positivity)) err
    _ = _ := by field_simp <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
