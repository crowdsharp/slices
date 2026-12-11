/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b38-minkowski-quartic-discriminant-floor/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minkowski Totally Complex Quartic Discriminant Floor |d_K| ≥ (π/4)⁴ · 4⁸ / (4!)² = 4π⁴ / 9 ≥ C (`C <= (pi / 4)^4 * (4^8 / (24)^2) = 4 * pi^4 / 9  (43.292929...; sharp quartic min |d_K| = 117)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let x : ℝ := (Real.pi / 4) ^ 4 * ((4 : ℝ) ^ 8 / ((Nat.factorial 4 : ℝ) ^ 2))
  (∑ j ∈ Finset.range 21, (1 : ℕ)) = 21 ∧
  (C ≤ x)

theorem target_bound : target_pred (4329292934/100000000) := by
  dsimp only [target_pred]
  refine ⟨by norm_num,?_⟩
  have hπ : (3.14159265358979323846 : ℝ) / 4 ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_right Real.pi_gt_d20.le (by norm_num)
  have hp := pow_le_pow_left₀ (by norm_num :
    (0 : ℝ) ≤ (3.14159265358979323846 : ℝ) / 4) hπ 4
  calc
    _ ≤ ((3.14159265358979323846 : ℝ)/4)^4 *
      ((4 : ℝ)^8 / ((Nat.factorial 4 : ℝ)^2)) := by norm_num [Nat.factorial]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by norm_num [Nat.factorial])

#print axioms target_bound

end SharpBounds
