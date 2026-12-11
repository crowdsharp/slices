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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b84-grover-n4-exact-1query/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact 1-query Grover success probability for `N = 4`: `Real.sin (3 * (Real.pi / 6)) ^ 2 = 1 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let θ : ℝ := Real.pi / 6
  (∑ j ∈ Finset.range 21, (1 : ℕ)) = 21 ∧
  (C ≤ Real.sin (3 * θ) ^ 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one], ?_⟩
  change (1:ℝ) ≤ Real.sin (3 * (Real.pi / 6)) ^ 2
  rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
