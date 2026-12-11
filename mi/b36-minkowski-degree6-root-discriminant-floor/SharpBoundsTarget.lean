import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mi/b36-minkowski-degree6-root-discriminant-floor/ (exclude .lake/) -/


namespace SharpBounds

/-- Minkowski Totally Complex Degree-6 Root-Discriminant Floor |d_K|^{1/6} ≥ (π/4) · 36 / (720)^{1/3} ≥ C (`C <= (pi / 4) * 36 / (720)^(1/3) = 9 * pi / (720)^(1/3)  (3.15462846...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r ∧ r ^ 3 = 720 → C * r ≤ 9 * Real.pi

theorem target_bound : target_pred (63092569/20000000) := by
  intro r hr
  have hrUpper : r ≤ (8962809494 / 1000000000 : ℝ) := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (by norm_num) (by decide : (3 : ℕ) ≠ 0)
    rw [hr.2] at hp
    norm_num at hp
  calc
    _ ≤ (63092569 / 20000000 : ℝ) * (8962809494 / 1000000000) :=
      mul_le_mul_of_nonneg_left hrUpper (by norm_num)
    _ ≤ _ := by linarith only [Real.pi_gt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
