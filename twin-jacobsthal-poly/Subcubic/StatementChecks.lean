import Subcubic.PowerIntervals
import Oppermann.Window2Constants
import Mathlib.Data.Nat.Totient

/-! Checks of literal manuscript statements, separate from the main proof chain. -/
namespace Subcubic
open scoped BigOperators

def oddSelbergDenominatorNat (W : ℕ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 W, if Odd d ∧ Squarefree d then 1/(Nat.totient d : ℚ) else 0

theorem odd_selberg_denominator_nine : oddSelbergDenominatorNat 9 = 23/12 := by
  have hI : Finset.Icc 1 9 = ({1,2,3,4,5,6,7,8,9} : Finset ℕ) := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have h9 : ¬ Squarefree (9 : ℕ) := by
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp h 3 hp3 (by decide)
  norm_num [oddSelbergDenominatorNat, hI, Nat.odd_iff, hp3.squarefree,
    hp5.squarefree, hp7.squarefree, h9, Nat.totient_prime hp3,
    Nat.totient_prime hp5, Nat.totient_prime hp7]

/-- At D=81, the printed `2*J(sqrt D)` consequence in Lemma 4.5 is false. -/
theorem printed_selberg_consequence_fails :
    ¬ (Real.log 81 + (287/100 : ℝ) ≤ 2*(oddSelbergDenominatorNat 9 : ℝ)) := by
  rw [odd_selberg_denominator_nine]
  have hlog2 := Oppermann.Window2.log_two_bounds.1
  have hlog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have h48 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 81)
  rw [hlog4] at h48
  push_cast
  linarith

/-- The correct consequence has coefficient four, as also used by the checker. -/
theorem corrected_selberg_consequence {D J c : ℝ} (hD : 0 < D)
    (hJ : c < 4*(J-(1/2)*Real.log (Real.sqrt D))) :
    Real.log D+c < 4*J := by
  rw [Real.log_sqrt hD.le] at hJ
  linarith

/-- Uniform replacement for the reversed exponent comparison in Lemma 4.1(a). -/
theorem subcubic_base_lower_certificate :
    (7*10^16 : ℝ) < (132*10^40 : ℝ)^((2 : ℝ)/5) := by
  apply lt_fractional_power_of_power_lt (m := 2) (n := 5) (by norm_num) (by norm_num)
  norm_num

theorem uniform_subcubic_base_lower {x β : ℝ} (hx : 1 ≤ x) (hβ : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) : (7*10^16 : ℝ) < x := by
  have hpow := Real.rpow_le_rpow_of_exponent_le hx hβ
  have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 132*10^40)
    (hX.trans hpow) (by norm_num : (0 : ℝ) ≤ 2/5)
  rw [← Real.rpow_mul (by linarith : 0 ≤ x), show (5/2 : ℝ)*(2/5) = 1 by norm_num,
    Real.rpow_one] at h
  exact subcubic_base_lower_certificate.trans_le h

end Subcubic
