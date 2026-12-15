import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Legendre Valuation v_{3}(81!) ≥ C (Exact 40) (Exact 3-adic valuation of 81!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 8, 81 / (3 ^ j) : ℕ) : ℝ) ∧
  (3 ^ 40 ∣ Nat.factorial 81)

theorem target_bound : target_pred (40) := by
  have hsum : (∑ j ∈ Finset.Icc 1 8, 81 / (3 ^ j) : ℕ) = 40 := rfl
  constructor
  · exact_mod_cast (le_of_eq hsum.symm)
  · have hp : Nat.Prime 3 := by norm_num
    have hlog : Nat.log 3 81 < 9 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by norm_num)).mpr (by norm_num)
    have hI : Finset.Ico 1 9 = (Finset.Icc 1 8 : Finset ℕ) := rfl
    apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero 81)).mpr
    rw [Nat.factorization_factorial hp hlog, hI, hsum]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
