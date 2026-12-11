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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under on/b67-onsager-2d-ising-tc/ (exclude .lake/) -/


namespace SharpBounds

/-- Onsager's exact 2D Ising critical temperature `2 / log(1 + √2) ≥ C` (`≈ 2.269185`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℝ := 1 + Real.sqrt 2
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (C ≤ 2 / Real.log k)

theorem target_bound : target_pred (453837/200000) := by
  refine ⟨by simp,?_⟩
  have hs : Real.sqrt 2 ≤ (1767766953/1250000000 : ℝ) := by
    apply (Real.sqrt_le_iff).2
    norm_num
  have ha : 1 < 1 + Real.sqrt 2 := by
    have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    linarith only [hp]
  have hb : 1 + Real.sqrt 2 ≤ Real.exp (400000/453837) := calc
    _ ≤ 1 + (1767766953/1250000000 : ℝ) := add_le_add_right hs 1
    _ ≤ ∑ i ∈ Finset.range 11, (400000/453837 : ℝ)^i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by norm_num) 11
  have hl := (Real.log_le_iff_le_exp (show 0 < 1 + Real.sqrt 2 by linarith only [ha])).2 hb
  apply (le_div_iff₀ (Real.log_pos ha)).2
  calc
    _ ≤ (453837/200000 : ℝ) * (400000/453837 : ℝ) := mul_le_mul_of_nonneg_left hl (by norm_num)
    _ = 2 := by norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
