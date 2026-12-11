import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b76-delaunay-triangulation-edges/ (exclude .lake/) -/


namespace SharpBounds

/-- Planar triangulation edge-to-vertex ratio ceiling: `∀ n ≥ 3, (3 * n - 6 : ℝ) / n ≤ C` (`C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ((3 * n - 6 : ℕ) : ℝ) / (n : ℝ) ≤ C

theorem target_bound : target_pred (3) := by
  intro n hn
  apply (div_le_iff₀ (by exact_mod_cast (show 0<n by omega))).2
  exact_mod_cast Nat.sub_le (3*n) 6

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
