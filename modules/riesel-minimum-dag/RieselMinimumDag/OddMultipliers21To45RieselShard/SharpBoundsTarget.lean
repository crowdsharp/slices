import RieselMinimumDag.Specs
import Mathlib.Tactic.NormNum.Prime

namespace RieselMinimumDag.OddMultipliers21To45RieselShard

theorem odd_k_21_45_riesel_ok : Specs.OddMultipliers21To45RieselShardSpec := by
  intro k hodd hlo hhi
  have h : k = 21 ∨ k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 ∨ k = 31 ∨ k = 33 ∨
      k = 35 ∨ k = 37 ∨ k = 39 ∨ k = 41 ∨ k = 43 ∨ k = 45 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩

#print axioms odd_k_21_45_riesel_ok
end RieselMinimumDag.OddMultipliers21To45RieselShard
