/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_sophie_germain_factor_gt_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_sophie_germain_factor_gt_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-sophie-germain-factor-gt-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-sophie-germain-factor-gt-one/ (exclude .lake/) -/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Lower Factor Positivity: n ≥ 2 ⟹ n² − 2n + 2 = (n − 1)² + 1 ≥ 2 (`lemma-w6-sophie-germain-factor-gt-one`):
    Certifies that the smaller Sophie Germain factor exceeds 1 for all n ≥ 2, forcing n⁴ + 4 to be composite. -/
def lemma_w6_sophie_germain_factor_gt_one_spec : Prop :=
  ∀ n : ℤ, 2 ≤ n → 2 ≤ n ^ 2 - 2 * n + 2

private theorem factor_lower (n : ℤ) (hn : 2 ≤ n) : 2 ≤ n ^ 2 - 2 * n + 2 := by
  have h : 0 ≤ n * (n - 2) := mul_nonneg (by omega) (by omega)
  nlinarith only [h]

theorem target_lemma : lemma_w6_sophie_germain_factor_gt_one_spec := factor_lower

#print axioms target_lemma

end CrowdSharp.Lemmas
