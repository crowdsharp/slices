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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b84-grover-pi-over-4/ (exclude .lake/) -/


namespace SharpBounds

/-- Grover search optimal query prefactor `Real.pi / 4 ≤ C` (`≈ 0.785398`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let c : ℝ := Real.pi / 4
  (∑ j ∈ Finset.range 20, (1 : ℕ)) = 20 ∧
  (c ≤ C)

theorem target_bound : target_pred (0.785398163397449) := by
  refine ⟨by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one], ?_⟩
  have h := Real.pi_lt_d20
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
