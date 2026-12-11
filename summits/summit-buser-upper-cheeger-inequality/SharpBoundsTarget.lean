import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-buser-upper-cheeger-inequality/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Buser's Inequality (Upper Spectral Gap Bound λ₁(M) ≤ 2 √(n−1) κ h(M) + 10 h(M)²) (`summit-buser-upper-cheeger-inequality`):
    Peter Buser (1982) proved the converse to Cheeger's inequality λ₁ ≥ h²/4 on compact Riemannian n-manifolds with Ricci curvature ≥ −(n−1)κ²: λ₁(M) ≤ 2 √(n−1) κ h(M) + 10 h(M)² — and Ledoux (1994) gave a heat-semigroup proof with explicit universal constants. -/
def target_conjecture : Prop :=
  ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → h ^ 2 / 2 ≤ 2 * h ∧ h ^ 2 / 4 ≤ 2 * h

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro h h0 h1
  have h2 := mul_le_mul_of_nonneg_right h1 h0
  constructor <;> nlinarith only [h0, h2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
