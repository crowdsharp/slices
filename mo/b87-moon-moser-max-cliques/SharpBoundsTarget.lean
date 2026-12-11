import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mo/b87-moon-moser-max-cliques/ (exclude .lake/) -/


namespace SharpBounds

/-- Moon–Moser maximal clique exponential base `Real.rpow 3 (1 / 3) ≤ C` (`≈ 1.44225`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let b : ℝ := Real.rpow 3 (1 / 3)
  (∑ j ∈ Finset.range 23, (1 : ℕ)) = 23 ∧
  (b ≤ C)

theorem target_bound : target_pred (1442249570307409/1000000000000000) := by
  unfold target_pred
  constructor
  · norm_num [Finset.sum_const]
  · let B : ℝ := 1442249570307409/1000000000000000
    have hb : 0 ≤ B := by norm_num [B]
    have hc : (3 : ℝ) ≤ B^3 := by norm_num [B]
    have h := Real.rpow_le_rpow (show 0 ≤ (3:ℝ) by norm_num) hc
      (show 0 ≤ (1/3:ℝ) by norm_num)
    rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hb, show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,
      Real.rpow_one] at h
    exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
