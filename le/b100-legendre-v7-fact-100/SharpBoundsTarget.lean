import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Legendre Valuation v_{7}(100!) ≥ C (Exact 16) (Exact 7-adic valuation of 100!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 8, 100 / (7 ^ j) : ℕ) : ℝ) ∧
  (7 ^ 16 ∣ Nat.factorial 100)

theorem target_bound : target_pred (16) := by
  have hsum : (∑ j ∈ Finset.Icc 1 8, 100 / (7 ^ j) : ℕ) = 16 := rfl
  constructor
  · exact_mod_cast (le_of_eq hsum.symm)
  · have hp : Nat.Prime 7 := by norm_num
    have hlog : Nat.log 7 100 < 9 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by norm_num)).mpr (by norm_num)
    have hI : Finset.Ico 1 9 = (Finset.Icc 1 8 : Finset ℕ) := rfl
    apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero 100)).mpr
    rw [Nat.factorization_factorial hp hlog, hI, hsum]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
