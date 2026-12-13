import HedgeRegretDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HedgeRegretDag.OptimalHedgeStepSizeEvaluationAdapter

theorem optimal_hedge_eta_ok : Specs.OptimalHedgeStepSizeEvaluationAdapterSpec := by
  intro N T hN hT η
  let L := Real.log (N : ℝ)
  let t : ℝ := T
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have ht : 0 < t := by
    change (0 : ℝ) < (T : ℝ)
    exact_mod_cast (show 0 < T by omega)
  have harg : 0 < 8 * L / t := div_pos (mul_pos (by norm_num) hL) ht
  have hη : 0 < η := Real.sqrt_pos.mpr harg
  have hηsq : η ^ 2 * t = 8 * L := (eq_div_iff ht.ne').mp (Real.sq_sqrt harg.le)
  have hbal : L / η = η * t / 8 := by
    field_simp
    nlinarith only [hηsq]
  refine ⟨hη, ?_⟩
  change L / η + η * t / 8 = Real.sqrt (1 / 2 * t * L)
  have hs : (η * (t / 4)) ^ 2 = 1 / 2 * t * L := by
    nlinarith only [congrArg (fun r : ℝ => r * t) hηsq]
  have hnon : 0 ≤ 1 / 2 * t * L := by positivity
  have hnon' : 0 ≤ η * (t / 4) := by positivity
  rw [hbal, show η * t / 8 + η * t / 8 = η * (t / 4) by ring]
  apply le_antisymm
  · exact (sq_le_sq₀ hnon' (Real.sqrt_nonneg _)).mp (by rw [hs, Real.sq_sqrt hnon])
  · exact (sq_le_sq₀ (Real.sqrt_nonneg _) hnon').mp (by rw [hs, Real.sq_sqrt hnon])

#print axioms optimal_hedge_eta_ok
end HedgeRegretDag.OptimalHedgeStepSizeEvaluationAdapter
