import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

namespace SharpBounds

/-- Stride-traded exponent-1/5 deterministic factoring sub-log saving c₁' ≤ (3/50) log(W/φ(W)) on admissible wheels. -/
def FactoringOneFifthSaving (c1_prime : ℝ) : Prop :=
  0 < c1_prime ∧ ∃ (p : ℕ), Nat.Prime p ∧ p ≤ 7 ∧
    c1_prime ≤ (3 / 50 : ℝ) * Real.log ((p : ℝ) / ((p - 1 : ℕ) : ℝ))

theorem factoring_saving_iff (c : ℝ) :
    FactoringOneFifthSaving c ↔ 0 < c ∧ c ≤ (3 / 50 : ℝ) * Real.log 2 := by
  constructor
  · rintro ⟨hc, p, hp, _, hbound⟩
    have hp₂ : 2 ≤ p := hp.two_le
    have hp₂' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp₂
    have hden : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < p - 1 by omega)
    have hratio : (p : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 2 := by
      apply (div_le_iff₀ hden).2
      rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
      linarith only [hp₂']
    have hpos : 0 < (p : ℝ) / ((p - 1 : ℕ) : ℝ) :=
      div_pos (lt_of_lt_of_le (by norm_num) hp₂') hden
    exact ⟨hc, hbound.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hpos hratio) (by norm_num))⟩
  · rintro ⟨hc, hbound⟩
    exact ⟨hc, 2, Nat.prime_two, by omega, by simpa using hbound⟩

/-- The optimal locked coefficient lies in an interval of width 10⁻⁴⁰. -/
theorem factoring_saving_enclosure :
    (83177661667193437130067854574981188169 / 2000000000000000000000000000000000000000 : ℝ) ≤ (3 / 50 : ℝ) * Real.log 2 ∧
      (3 / 50 : ℝ) * Real.log 2 < (415888308335967185650339272874905940846 / 10000000000000000000000000000000000000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 44
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 44
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem target_bound : FactoringOneFifthSaving (83177661667193437130067854574981188169 / 2000000000000000000000000000000000000000) :=
  (factoring_saving_iff _).mpr ⟨by norm_num, factoring_saving_enclosure.1⟩

#print axioms SharpBounds.target_bound

end SharpBounds
