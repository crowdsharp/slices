import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under qu/b82-quadratic-variation-slope/ (exclude .lake/) -/


namespace SharpBounds

/-- Brownian quadratic variation slope `[W, W]_t / t = t / t = 1 ≥ C` for `t > 0`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    C ≤ (∑ k ∈ Finset.range n, (((1 : ℝ) / Real.sqrt (n : ℝ)) ^ 2))

theorem target_bound : target_pred (1) := by
  intro n hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, one_pow,
    Real.sq_sqrt hpos.le]
  rw [mul_one_div, div_self hpos.ne']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
