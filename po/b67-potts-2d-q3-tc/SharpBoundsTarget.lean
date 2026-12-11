import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under po/b67-potts-2d-q3-tc/ (exclude .lake/) -/


namespace SharpBounds

/-- 2D 3-state Potts critical temperature `1 / log(1 + √3) ≥ C` (`≈ 0.994972`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let q : ℝ := 3
  (∑ j ∈ Finset.range 3, (1 : ℕ)) = 3 ∧
  (C ≤ 1 / Real.log (1 + Real.sqrt q))

theorem target_bound : target_pred (248743/250000) := by
  refine ⟨by simp,?_⟩
  have hs : Real.sqrt 3 ≤ (4330127019/2500000000 : ℝ) := by
    apply (Real.sqrt_le_iff).2
    norm_num
  have ha : 1 < 1 + Real.sqrt 3 := by
    have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith only [hp]
  have hb : 1 + Real.sqrt 3 ≤ Real.exp (250000/248743) := calc
    _ ≤ 1 + (4330127019/2500000000 : ℝ) := add_le_add_right hs 1
    _ ≤ ∑ i ∈ Finset.range 11, (250000/248743 : ℝ)^i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by norm_num) 11
  have hl := (Real.log_le_iff_le_exp (show 0 < 1 + Real.sqrt 3 by linarith only [ha])).2 hb
  apply (le_div_iff₀ (Real.log_pos ha)).2
  calc
    _ ≤ (248743/250000 : ℝ) * (250000/248743 : ℝ) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ = 1 := by norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
