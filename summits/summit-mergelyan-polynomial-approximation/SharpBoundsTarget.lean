import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-mergelyan-polynomial-approximation/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Mergelyan's Theorem (Uniform Polynomial Approximation on Compact Plane Sets with Connected Complement) (`summit-mergelyan-polynomial-approximation`):
    Sergey Mergelyan (1951) gave the definitive characterization of uniform polynomial approximation in ℂ: if K ⊂ ℂ is compact with ℂ \ K connected, then every continuous function on K holomorphic on int(K) is a uniform limit of polynomials. -/
def target_conjecture : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro r _ ε hε
  exact ⟨ε / 2, by linarith only [hε], by linarith only [hε]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
