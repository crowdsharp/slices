import SubmodularGreedyDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace SubmodularGreedyDag.OneMinusInvPowLeExpNegOneWitness

theorem one_minus_inv_exp_ok : Specs.OneMinusInvPowLeExpNegOneWitnessSpec := by
  intro k hk
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) := zero_lt_one.trans_le hkR
  have hdiv : 1 / (k : ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa using hkR)
  have hexp : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    simpa only [sub_eq_add_neg, add_comm (1 : ℝ)] using Real.add_one_le_exp (-(1 / (k : ℝ)))
  calc
    _ ≤ (Real.exp (-(1 / (k : ℝ)))) ^ k :=
      pow_le_pow_left₀ (sub_nonneg.mpr hdiv) hexp k
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

#print axioms one_minus_inv_exp_ok
end SubmodularGreedyDag.OneMinusInvPowLeExpNegOneWitness
