import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace TwinBrunSieve.Certificate70
open scoped BigOperators

noncomputable def prefixFactor (p : ℕ) : ℝ :=
  if p=2 then 1 else (p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)^2

theorem prefixFactor_two : prefixFactor 2 = 1 := by norm_num [prefixFactor]

/-- Product through the integer N, including the prime N itself. -/
noncomputable def twinPrefix (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range (N+1), if p.Prime then prefixFactor p else 1

theorem twinPrefix_step (n : ℕ) :
    twinPrefix (n+1) = twinPrefix n * (if (n+1).Prime then prefixFactor (n+1) else 1) :=
  Finset.prod_range_succ _ _

theorem factor_unit_interval {p : ℕ} (hp : p.Prime) : 0 < prefixFactor p ∧ prefixFactor p ≤ 1 := by
  by_cases h2 : p = 2
  · simp [h2,prefixFactor_two]
  have hg : 2 < p := by have := hp.two_le; omega
  have hr : (2:ℝ) < p := by exact_mod_cast hg
  rw [prefixFactor, if_neg h2]
  constructor
  · exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))
  · apply (div_le_one (sq_pos_of_pos (by linarith))).mpr
    nlinarith

theorem twinPrefix_pos (N : ℕ) : 0 < twinPrefix N := by
  apply Finset.prod_pos
  intro p _
  split
  · exact (factor_unit_interval ‹p.Prime›).1
  · norm_num

theorem twinPrefix_antitone : Antitone twinPrefix := by
  apply antitone_nat_of_succ_le
  intro n
  rw [twinPrefix_step]
  apply mul_le_of_le_one_right (twinPrefix_pos n).le
  split
  · exact (factor_unit_interval ‹(n+1).Prime›).2
  · exact le_rfl

end TwinBrunSieve.Certificate70
