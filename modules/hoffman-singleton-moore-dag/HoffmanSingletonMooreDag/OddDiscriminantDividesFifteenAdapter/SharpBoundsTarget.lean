import HoffmanSingletonMooreDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace HoffmanSingletonMooreDag.OddDiscriminantDividesFifteenAdapter


theorem odd_disc_div15_ok : HoffmanSingletonMooreDag.Specs.OddDiscriminantDividesFifteenAdapterSpec := by
  intro d s hd hs hdiv
  have hn : 2 * d ≤ d ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right d hd
  rw [ite_eq_left hn] at hdiv
  have hdivZ : (s : ℤ) ∣ (d : ℤ)^2 - 2 * (d : ℤ) := by
    have hh : (s : ℤ) ∣ ((d^2 - 2*d : ℕ) : ℤ) := by exact_mod_cast hdiv
    simpa only [Nat.cast_sub hn, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hh
  have hs3 : 3 ≤ 4*d := by omega
  have hnEq : s^2 + 3 = 4*d := by omega
  have hz : (s : ℤ)^2 + 3 = 4*(d : ℤ) := by exact_mod_cast hnEq
  have hpoly : 16 * ((d : ℤ)^2 - 2*(d : ℤ)) =
      (s : ℤ) * ((s : ℤ)^3 - 2*(s : ℤ)) - 15 := by
    calc
      _ = (4*(d : ℤ))^2 - 8*(4*(d : ℤ)) := by ring
      _ = _ := by rw [← hz]; ring
  have hm : (s : ℤ) ∣ (s : ℤ) * ((s : ℤ)^3 - 2*(s : ℤ)) - 15 := by
    rw [← hpoly]
    exact dvd_mul_of_dvd_right hdivZ _
  have ht : (s : ℤ) ∣ (15 : ℤ) := by
    have h1 : (s : ℤ) ∣ (s : ℤ) * ((s : ℤ)^3 - 2*(s : ℤ)) := dvd_mul_right _ _
    simpa using dvd_sub h1 hm
  have ht' : s ∣ 15 := by exact_mod_cast ht
  have hle : s ≤ 15 := Nat.le_of_dvd (by decide) ht'
  interval_cases s <;> norm_num at ht' <;> norm_num at hs <;> omega

end HoffmanSingletonMooreDag.OddDiscriminantDividesFifteenAdapter
