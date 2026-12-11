/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_two_interval_1d_kneser_poulsen/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 1D Two-Ball (N = 2, Unequal Radii r₁, r₂) Exact Kneser–Poulsen Union-Length Monotonicity (`lemma-two-interval-1d-kneser-poulsen`): In 1D (and symmetrically along the center axis in ℝ^d for N = 2 balls), the union measure 2r₁ + 2r₂ − max(0, r₁ + r₂ − dist) is monotone non-decreasing in center separation dist = |p₁ − p₂|. -/
def lemma_two_interval_1d_kneser_poulsen_spec : Prop :=
  ∀ (r₁ r₂ d_p d_q : ℝ),
    0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ d_q → d_q ≤ d_p →
    2 * r₁ + 2 * r₂ - max 0 (r₁ + r₂ - d_p) ≥
      2 * r₁ + 2 * r₂ - max 0 (r₁ + r₂ - d_q)

theorem target_lemma : lemma_two_interval_1d_kneser_poulsen_spec := by
  intro r₁ r₂ dₚ dᵩ _ _ _ h
  exact sub_le_sub_left (max_le_max le_rfl (sub_le_sub_left h _)) _

#print axioms target_lemma

end CrowdSharp.Lemmas
