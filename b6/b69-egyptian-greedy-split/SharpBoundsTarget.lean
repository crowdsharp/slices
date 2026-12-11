/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eg/b69-egyptian-greedy-split/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Egyptian fraction splitting identity `|1/n - (1/(n+1) + 1/(n*(n+1)))| ≤ C` for `n ≥ 1` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    |(1 : ℝ) / (n : ℝ) - (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) * ((n : ℝ) + 1)))| ≤ C

private theorem split_eq (t : ℝ) (ht : t ≠ 0) (ht' : t + 1 ≠ 0) :
    1 / t = 1 / (t + 1) + 1 / (t * (t + 1)) := by
  field_simp

theorem target_bound : target_pred 0 := by
  intro n hn
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnext : (n : ℝ) + 1 ≠ 0 :=
    ne_of_gt (add_pos hpos zero_lt_one)
  rw [split_eq n (ne_of_gt hpos) hnext, sub_self, abs_zero]

#print axioms target_bound

end SharpBounds
