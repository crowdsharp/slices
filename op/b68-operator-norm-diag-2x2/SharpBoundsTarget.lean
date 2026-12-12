import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under op/b68-operator-norm-diag-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Diagonal operator norm bound `√((a*x)^2 + (b*y)^2) ≤ C * max |a| |b| * √(x^2 + y^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b x y : ℝ,
    Real.sqrt ((a * x) ^ 2 + (b * y) ^ 2) ≤ C * max |a| |b| * Real.sqrt (x ^ 2 + y ^ 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b x y
  rw [one_mul]
  let M := max |a| |b|
  have hm : 0 ≤ M := (abs_nonneg a).trans (le_max_left _ _)
  have ha : a ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hb : b ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have h : (a * x) ^ 2 + (b * y) ^ 2 ≤ M ^ 2 * (x ^ 2 + y ^ 2) := by
    calc
      _ = a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 := by ring
      _ ≤ M ^ 2 * x ^ 2 + M ^ 2 * y ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
      _ = _ := by ring
  apply (Real.sqrt_le_sqrt h).trans_eq
  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hm]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
