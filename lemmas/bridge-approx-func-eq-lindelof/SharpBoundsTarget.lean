/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-approx-func-eq-lindelof/ -/

import Mathlib.Analysis.Complex.Basic

namespace CrowdSharp.Lemmas

/-- Triangle-inequality bridge: if |χ| = 1, then |S + χ S̄ + R| ≤ 2|S| + |R| on the critical line. -/
def bridge_afe_triangle_spec : Prop :=
  ∀ (S χ R : ℂ), ‖χ‖ = 1 →
    ‖S + χ * starRingEnd ℂ S + R‖ ≤ 2 * ‖S‖ + ‖R‖

theorem target_lemma : bridge_afe_triangle_spec := by
  intro S χ R hχ
  calc
    _ ≤ ‖S + χ * starRingEnd ℂ S‖ + ‖R‖ := norm_add_le _ _
    _ ≤ ‖S‖ + ‖χ * starRingEnd ℂ S‖ + ‖R‖ := add_le_add_left (norm_add_le _ _) _
    _ = _ := by simp [norm_mul, hχ, two_mul]

#print axioms target_lemma

end CrowdSharp.Lemmas
