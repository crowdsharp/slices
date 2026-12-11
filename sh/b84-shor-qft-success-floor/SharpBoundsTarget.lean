import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sh/b84-shor-qft-success-floor/ (exclude .lake/) -/


namespace SharpBounds

/-- Quantum Phase Estimation / Shor nearest-bin probability floor `4 / Real.pi ^ 2 ≥ C` (`≈ 0.405285`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := 4 / Real.pi ^ 2
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (C ≤ p)

theorem target_bound : target_pred (0.405284734569351) := by
  refine ⟨by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one], ?_⟩
  change (0.405284734569351:ℝ) ≤ 4 / Real.pi ^ 2
  have hpi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
  exact (mul_le_mul_of_nonneg_left hpi (by norm_num)).trans (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
