import LovaszSaksLogrankDag.Specs

open scoped Classical

namespace LovaszSaksLogrankDag.RankThreePlusLovaszSaksGate


theorem rank_three_plus_logrank_gate_ok : LovaszSaksLogrankDag.Specs.RankThreePlusLovaszSaksGateSpec := by
  intro hempty hexp hrankTwo hlarge
  obtain ⟨C, k, hC, hk, hlarge⟩ := hlarge
  refine ⟨C, k, by linarith, hk, ?_⟩
  intro m n r M U V hr hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogr : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hterm : 0 ≤ (Real.log (r : ℝ) / Real.log 2 + 1)^k :=
    pow_nonneg (by positivity) _
  by_cases hEmpty : m = 0 ∨ n = 0
  · obtain ⟨lbl, R, S, v, hcov, hrect⟩ := hempty m n M hEmpty
    refine ⟨1, lbl, R, S, v, le_rfl, ?_, hcov, hrect⟩
    simp only [Nat.cast_one, Real.log_one, zero_div]
    exact mul_nonneg (by linarith) hterm
  push Not at hEmpty
  rcases eq_or_lt_of_le hr with rfl | hr
  · obtain ⟨K, hK, hbound, lbl, R, S, v, hcov, hrect⟩ := hrankTwo hexp m n M U V hM
    refine ⟨K, lbl, R, S, v, hK, hbound.trans ?_, hcov, hrect⟩
    have hbase : (1 : ℝ) ≤ Real.log 2 / Real.log 2 + 1 := by rw [div_self hlog2.ne']; norm_num
    have hpow : (Real.log 2 / Real.log 2 + 1)^1 ≤ (Real.log 2 / Real.log 2 + 1)^k :=
      pow_le_pow_right₀ hbase hk
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hC (by simpa only [Nat.cast_ofNat] using hterm))
  · obtain ⟨K, hK, hbound, lbl, R, S, v, hcov, hrect⟩ :=
      hlarge m n r M U V (by omega) (by omega) (by omega) hM
    exact ⟨K, lbl, R, S, v, hK, hbound, hcov, hrect⟩

end LovaszSaksLogrankDag.RankThreePlusLovaszSaksGate
