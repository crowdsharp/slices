import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-arikan-polar-minus-bhattacharyya-z-5-7/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-arikan-polar-minus-bhattacharyya-z-5-7` — Coding Theory · Arıkan Polar Channel Splitting):
    Arıkan Polar Check-Node Bhattacharyya Upper Envelope at Channel Noise z₀ = 5/7.
    Erdal Arıkan's (2009) exact binary erasure / extremal check-node Bhattacharyya ceiling 2z₀ − z₀² = 45/49 for component channels with Z(W_i) ≤ 5/7, strictly below union bound 2z₀ = 10/7. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ z₁ z₂ : ℝ,
    0 ≤ z₁ → z₁ ≤ ((5 : ℝ) / (7 : ℝ)) → 0 ≤ z₂ → z₂ ≤ ((5 : ℝ) / (7 : ℝ)) →
    z₁ + z₂ - z₁ * z₂ ≤ C

theorem target_bound : target_pred (45/49) := by
  refine ⟨by norm_num, ?_⟩
  intro x y _ hx _ hy
  have h1 := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1-y by linarith only [hy])
  have h2 := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1-(5/7:ℝ) by norm_num)
  nlinarith only [h1,h2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
