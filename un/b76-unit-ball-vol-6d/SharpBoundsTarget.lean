import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under un/b76-unit-ball-vol-6d/ (exclude .lake/) -/


namespace SharpBounds

/-- Volume of unit Euclidean 6-ball `Real.pi ^ 3 / 6 ≥ C` (`≈ 5.167713`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℕ := 3
  (∑ j ∈ Finset.range 20, (1 : ℕ)) = 20 ∧
  (C ≤ Real.pi ^ k / ((Nat.factorial k : ℕ) : ℝ))

theorem target_bound : target_pred (5.167712780049969) := by
  refine ⟨by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_id, mul_one], ?_⟩
  change (5.167712780049969 : ℝ) ≤ Real.pi ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ)
  have hfac : Nat.factorial 3 = 6 := rfl
  rw [hfac]
  apply (le_div_iff₀ (by norm_num)).mpr
  exact (by norm_num : (5.167712780049969 : ℝ) * (↑(6 : ℕ) : ℝ) ≤
    3.14159265358979323846 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 3)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
