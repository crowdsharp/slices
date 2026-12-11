import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-crossing-number-lemma-acns/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Crossing Number Lemma (cr(G) ≥ e³ / (64 n²) for Simple Graphs with e ≥ 4n) (`summit-crossing-number-lemma-acns`):
    Every simple graph with n vertices and e ≥ 4n edges has crossing number cr(G) ≥ e³ / (64 n²) (ACNS 1982; Leighton 1983; probabilistic 5-line proof via Euler's formula cr(G) ≥ e − 3n). -/
def target_conjecture : Prop :=
  ∀ (n e cr : ℝ), 0 < n → 4 * n ≤ e →
    (∀ p : ℝ, 0 < p → p ≤ 1 → p ^ 2 * e - 3 * p * n ≤ p ^ 4 * cr) →
    e ^ 3 / (64 * n ^ 2) ≤ cr

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro n e cr hn he H
  have he0 : 0 < e := by linarith
  let p := 4*n/e
  have hp0 : 0 < p := div_pos (by positivity) he0
  have h := H p hp0 ((div_le_one he0).mpr he)
  have hmul : p^2*e-3*p*n = p^4*(e^3/(64*n^2)) := by
    dsimp only [p]
    field_simp <;> ring
  exact le_of_mul_le_mul_left (hmul ▸ h) (pow_pos hp0 _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
