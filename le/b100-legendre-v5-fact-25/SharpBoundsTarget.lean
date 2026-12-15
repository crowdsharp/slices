import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Legendre Valuation v_{5}(25!) ≥ C (Exact 6) (Exact 5-adic valuation of 25!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 8, 25 / (5 ^ j) : ℕ) : ℝ) ∧
  (5 ^ 6 ∣ Nat.factorial 25)

theorem target_bound : target_pred (6) := by
  have hsum : (∑ j ∈ Finset.Icc 1 8, 25 / (5 ^ j) : ℕ) = 6 := rfl
  constructor
  · exact_mod_cast (le_of_eq hsum.symm)
  · have hp : Nat.Prime 5 := by norm_num
    have hlog : Nat.log 5 25 < 9 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by norm_num)).mpr (by norm_num)
    have hI : Finset.Ico 1 9 = (Finset.Icc 1 8 : Finset ℕ) := rfl
    apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero 25)).mpr
    rw [Nat.factorization_factorial hp hlog, hI, hsum]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
