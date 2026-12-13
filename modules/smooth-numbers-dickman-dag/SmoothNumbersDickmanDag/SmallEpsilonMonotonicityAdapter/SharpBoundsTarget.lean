import SmoothNumbersDickmanDag.Specs
import Mathlib.Tactic.Linarith

namespace SmoothNumbersDickmanDag.SmallEpsilonMonotonicityAdapter

theorem small_epsilon_monotonicity_ok : Specs.SmallEpsilonMonotonicityAdapterSpec := by
  intro small ε hε
  let δ := min ε (1 / 4 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨N₀, hN₀, hsmall⟩ := small δ hδ (min_le_right _ _)
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨m, hm, hprime⟩ := hsmall N hN
  have hnNat : 1 ≤ N := by omega
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnNat
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  have hrpow : (N : ℝ) ^ ((1 / 2 : ℝ) + δ) ≤ (N : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hf := Nat.floor_mono hrpow
  exact ⟨m, Finset.mem_Icc.mpr ⟨hlo, hhi.trans (Nat.add_le_add_left hf N)⟩,
    fun p hp => (hprime p hp).trans (Real.rpow_le_rpow_of_exponent_le hn hδε)⟩

#print axioms small_epsilon_monotonicity_ok

end SmoothNumbersDickmanDag.SmallEpsilonMonotonicityAdapter
