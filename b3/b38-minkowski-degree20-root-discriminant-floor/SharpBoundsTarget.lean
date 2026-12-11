/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b38-minkowski-degree20-root-discriminant-floor/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Degree-20 Minkowski Root-Discriminant Floor |d_K|^{1/20} ≥ (π/4) · 400 / (20!)^{1/10} ≥ C (`C <= (pi / 4) * 20^2 / (20!)^(1/10)  (4.555514... approaching pi * e^2 / 4 = 5.8044...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r ∧ r ^ 10 = (Nat.factorial 20 : ℝ) → C * r ≤ 100 * Real.pi

theorem target_bound : target_pred (455551426/100000000) := by
  rintro r ⟨hr,hpow⟩
  have hp : (100*3.14159265358979323846 : ℝ) ≤ 100*Real.pi :=
    mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num)
  have hP := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100*3.14159265358979323846) hp 10
  have hN : (455551426/100000000 : ℝ)^10 * (Nat.factorial 20 : ℝ) ≤
      (100*3.14159265358979323846 : ℝ)^10 := by norm_num [Nat.factorial]
  apply le_of_pow_le_pow_left₀ (by decide : (10 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow,hpow]
  exact hN.trans hP

#print axioms target_bound

end SharpBounds
