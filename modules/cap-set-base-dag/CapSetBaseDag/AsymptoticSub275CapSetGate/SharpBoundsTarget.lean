import CapSetBaseDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CapSetBaseDag.AsymptoticSub275CapSetGate


theorem asymptotic_sub275_cap_set_gate_ok : CapSetBaseDag.Specs.AsymptoticSub275CapSetGateSpec := by
  intro low _ fibers asym
  obtain ⟨N₀, β, K₁, _, hβ, hlt, hK, htail⟩ := asym
  let K := max K₁ ((3 : ℝ)^N₀)
  refine ⟨β, K, hlt, hK.trans_le (le_max_left _ _), ?_⟩
  intro n A hn hc
  have hβ0 : 0 ≤ β := by linarith
  have hp0 : 0 ≤ β^n := pow_nonneg hβ0 _
  by_cases h : N₀ ≤ n
  · exact (htail n A h hc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0)
  have hcap : (A.card : ℝ) ≤ 2 * (3 : ℝ)^(n-1) := by exact_mod_cast fibers low n A hn hc
  have hexp : n - 1 + 1 = n := by omega
  have hsmall : 2 * (3 : ℝ)^(n-1) ≤ (3 : ℝ)^n := calc
    _ ≤ (3 : ℝ)^(n-1) * 3 := by nlinarith [pow_nonneg (show 0 ≤ (3 : ℝ) by norm_num) (n-1)]
    _ = _ := by rw [← pow_succ, hexp]
  have hbeta : 1 ≤ β^n := one_le_pow₀ (by linarith)
  have hK0 : 0 ≤ K := le_of_lt (hK.trans_le (le_max_left _ _))
  calc
    _ ≤ (3 : ℝ)^n := hcap.trans hsmall
    _ ≤ (3 : ℝ)^N₀ := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ K := le_max_right _ _
    _ ≤ K * β^n := by simpa using mul_le_mul_of_nonneg_left hbeta hK0

end CapSetBaseDag.AsymptoticSub275CapSetGate
