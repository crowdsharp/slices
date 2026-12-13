/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b87-max-coverage-1-minus-inv-e/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Order.OrderClosed

open Filter Topology

namespace CrowdSharpGreedy

theorem exp_one_bracket :
    363916618873 / 133877442384 - (10 : ℝ) ^ (-20 : ℤ) ≤ Real.exp 1 ∧
    Real.exp 1 ≤ 363916618873 / 133877442384 + (10 : ℝ) ^ (-20 : ℤ) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp Real.exp_one_near_20
  constructor <;> norm_num at * <;> linarith only [hlo,hhi]

theorem greedy_limit :
    Tendsto (fun k : ℕ => 1 - (1 - 1 / (k : ℝ)) ^ k) atTop (𝓝 (1 - Real.exp (-1))) := by
  simpa only [neg_div,sub_eq_add_neg] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_one_add_div_pow_exp (-1))

theorem greedy_lower (k : ℕ) (hk : 1 ≤ k) : 1 - Real.exp (-1) ≤ 1 - (1 - 1 / (k : ℝ)) ^ k := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have kp : 0 < (k : ℝ) := lt_of_lt_of_le (by norm_num) hk'
  have hn : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr ((div_le_iff₀ kp).2 (by simpa using hk'))
  have h : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(1 / (k : ℝ)))
  have hp : (1 - 1 / (k : ℝ)) ^ k ≤ (Real.exp (-(1 / (k : ℝ)))) ^ k := pow_le_pow_left₀ hn h _
  rw [← Real.exp_nat_mul] at hp
  have he : (k : ℝ) * -(1 / (k : ℝ)) = -1 := by field_simp
  rw [he] at hp
  linarith only [hp]

end CrowdSharpGreedy


namespace SharpBounds

/-- Feige's optimal Max-k-Coverage approximation threshold `1 - Real.exp (-1) ≥ C` (`≈ 0.63212`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := 1 - Real.exp (-1)
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  (C ≤ r)

theorem target_bound : target_pred (0.63212055882855767840) := by
  change (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧ (0.63212055882855767840 : ℝ) ≤ 1 - Real.exp (-1)
  refine ⟨by simp, ?_⟩
  have he : Real.exp (-1) ≤ (1 - 0.63212055882855767840 : ℝ) := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) CrowdSharpGreedy.exp_one_bracket.1
  linarith only [he]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
