import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lo/b79-lovasz-theta-c5/ (exclude .lake/) -/


namespace SharpBounds

/-- Lovász theta & Shannon capacity of `C₅`: `Real.sqrt 5 ≥ C` (`≈ 2.236068`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℝ := 5
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (C ≤ Real.sqrt n)

theorem target_bound : target_pred (2236067977499789/1000000000000000) := by
  refine ⟨by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one], ?_⟩
  exact Real.le_sqrt_of_sq_le (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
