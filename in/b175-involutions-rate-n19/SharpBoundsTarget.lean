import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Involution Growth Exponent ln(I_19)/(19 ln 19) (n = 19). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((∑ k ∈ Finset.range (19 / 2 + 1), Nat.factorial 19 / (Nat.factorial (19 - 2 * k) * 2 ^ k * Nat.factorial k) : ℕ) : ℝ) / ((19 : ℝ) * Real.log (19 : ℝ))

private theorem certified_rate {t b n p q : ℕ}
    (hbase : 1 < b) (hn : 0 < n) (hq : 0 < q) (h : b ^ (p * n) ≤ t ^ q) :
    (p : ℝ) / q ≤ Real.log (t : ℝ) / ((n : ℝ) * Real.log (b : ℝ)) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hbase
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (b : ℝ) ^ (p * n) ≤ (t : ℝ) ^ q := by exact_mod_cast h
  have hl := Real.log_le_log (pow_pos (lt_trans zero_lt_one hb') _) hp
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul] at hl
  apply (le_div_iff₀ (mul_pos hn' (Real.log_pos hb'))).2
  calc
    _ = ((p : ℝ) * n * Real.log (b : ℝ)) / q := by ring
    _ ≤ Real.log (t : ℝ) := (div_le_iff₀ hq').2 (by rwa [mul_comm (Real.log (t : ℝ))])

set_option maxRecDepth 4096 in
theorem target_bound : target_pred (585 / 1468) := by
  have hcount : (∑ k ∈ Finset.range (19 / 2 + 1), Nat.factorial 19 /
        (Nat.factorial (19 - 2 * k) * 2 ^ k * Nat.factorial k) : ℕ) = 4809701440 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  unfold target_pred
  rw [hcount]
  exact certified_rate (t := 4809701440) (b := 19) (n := 19) (p := 585) (q := 1468)
    (by decide) (by decide) (by decide) (by decide +kernel)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
