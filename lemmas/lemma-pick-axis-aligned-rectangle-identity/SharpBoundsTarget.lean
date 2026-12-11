import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_pick_axis_aligned_rectangle_identity/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pick's Theorem on Axis-Aligned Lattice Rectangles [0, a] × [0, b] (2ab = 2(a − 1)(b − 1) + (2a + 2b) − 2) (`lemma-pick-axis-aligned-rectangle-identity`): An a × b lattice rectangle has (a − 1)(b − 1) strictly interior integer points and 2a + 2b boundary integer points, satisfying 2I + B − 2 = 2ab identically. -/
def lemma_pick_axis_aligned_rectangle_identity_spec : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    2 * a * b = 2 * ((a - 1) * (b - 1)) + (2 * a + 2 * b) - 2

theorem target_lemma : lemma_pick_axis_aligned_rectangle_identity_spec := by
  rintro (_ | a) (_ | b) ha hb
  all_goals first | omega | skip
  simp only [Nat.succ_sub_one]
  have h : 2 * (a + 1) * (b + 1) + 2 = 2 * (a * b) + (2 * (a + 1) + 2 * (b + 1)) := by ring
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
