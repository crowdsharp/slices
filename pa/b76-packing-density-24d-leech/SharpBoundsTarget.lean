/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b76-packing-density-24d-leech/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Optimal 24D Leech lattice packing density `π^12 / (Nat.factorial 12 : ℝ) ≥ C` (`≈ 0.00192957`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := Real.pi ^ 12 / ((Nat.factorial 12 : ℕ) : ℝ)
  (∑ j ∈ Finset.range 28, (1 : ℕ)) = 28 ∧
  (C ≤ d)

theorem target_bound : target_pred (0.00192957430940392304) := by
  refine ⟨by simp, ?_⟩
  rw [show ((Nat.factorial 12 : ℕ) : ℝ) = 479001600 by norm_num [Nat.factorial]]
  apply (le_div_iff₀ (show (0:ℝ) < 479001600 by norm_num)).2
  exact (by norm_num : (0.00192957430940392304:ℝ)*479001600 ≤ (3.14159265358979323846:ℝ)^12).trans
    (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 12)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
