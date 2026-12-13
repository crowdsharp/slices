import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fu/b143-fubini-cayley-gross-n25/ (exclude .lake/) -/


namespace SharpBounds

/-- Fubini Cayley–Gross Ratio a(25)/25! Scale (n = 25). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ 1 / (2 * (Real.log 2) ^ (25 + 1))

theorem target_bound : target_pred (68787261045653/10000000000) := by
  unfold target_pred
  have hseries := Real.log_div_le_sum_range_add (x := (1/3:ℝ)) (by norm_num) (by norm_num) 16
  have series_arg_hseries : (1 + (1/3:ℝ)) / (1 - (1/3:ℝ)) = (2:ℝ) := by norm_num
  rw [series_arg_hseries] at hseries
  norm_num [Finset.sum_range_succ] at hseries
  have hlog : Real.log 2 ≤ (13862943611199/20000000000000:ℝ) := by linarith only [hseries]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : Real.log 2 ^ (25+1) ≤ (13862943611199/20000000000000:ℝ) ^ (25+1) :=
    pow_le_pow_left₀ hpos.le hlog _
  apply (le_div_iff₀ (mul_pos (by norm_num) (pow_pos hpos _))).2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 2)) (by norm_num)).trans ?_
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
