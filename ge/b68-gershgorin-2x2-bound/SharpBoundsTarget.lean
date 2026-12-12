import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ge/b68-gershgorin-2x2-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- 2×2 Gershgorin spectral radius bound: if `a*x + b*y = λ*x`, `c*x + d*y = λ*y`, `(x, y) ≠ (0, 0)`, then `|λ| ≤ C * max(|a|+|b|, |c|+|d|)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c d x y lam : ℝ, (x ≠ 0 ∨ y ≠ 0) →
    a * x + b * y = lam * x → c * x + d * y = lam * y →
    |lam| ≤ C * max (|a| + |b|) (|c| + |d|)

private theorem row_bound {c d x y l : ℝ} (hle : |x| ≤ |y|) (hpos : 0 < |y|)
    (heq : c * x + d * y = l * y) : |l| ≤ |c| + |d| := by
  apply le_of_mul_le_mul_right ?_ hpos
  calc
    |l| * |y| = |c * x + d * y| := by rw [heq, abs_mul]
    _ ≤ |c| * |x| + |d| * |y| := by simpa only [abs_mul] using (abs_add_le (c * x) (d * y))
    _ ≤ (|c| + |d|) * |y| := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hle (abs_nonneg c)) le_rfl

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b c d x y lam hn hx hy
  rw [one_mul]
  rcases le_total |x| |y| with hymax | hxmax
  · have hpy : 0 < |y| := by
      apply abs_pos.mpr
      intro h0
      have h0x : x = 0 := abs_eq_zero.mp (le_antisymm (by simpa only [h0, abs_zero] using hymax) (abs_nonneg _))
      exact hn.elim (fun h => h h0x) (fun h => h h0)
    exact (row_bound hymax hpy hy).trans (le_max_right _ _)
  · have hpx : 0 < |x| := by
      apply abs_pos.mpr
      intro h0
      have h0y : y = 0 := abs_eq_zero.mp (le_antisymm (by simpa only [h0, abs_zero] using hxmax) (abs_nonneg _))
      exact hn.elim (fun h => h h0) (fun h => h h0y)
    exact (row_bound hxmax hpx (by rw [add_comm]; exact hx)).trans
      (by simpa only [add_comm |b| |a|] using le_max_left (|a| + |b|) (|c| + |d|))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
