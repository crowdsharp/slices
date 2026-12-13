import LovaszSaksLogrankDag.Specs
import Mathlib.Tactic.NormNum

namespace LovaszSaksLogrankDag.RankTwoCompleteLogRankEliminator

open Specs

theorem rank_two_logrank_ok : RankTwoCompleteLogRankEliminatorSpec := by
  intro h m n M U V hUV
  obtain ⟨K, hK, h8, hrect⟩ := h m n 2 M U V (by decide) hUV
  refine ⟨K, hK, ?_, hrect⟩
  have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hle : (K : ℝ) ≤ (2 : ℝ) ^ 3 := by exact_mod_cast h8
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < K by omega)) hle
  rw [Real.log_pow] at hl
  rw [div_self hpos.ne']
  apply (div_le_iff₀ hpos).mpr
  norm_num at hl ⊢
  nlinarith only [hl, hpos]

#print axioms rank_two_logrank_ok

end LovaszSaksLogrankDag.RankTwoCompleteLogRankEliminator
