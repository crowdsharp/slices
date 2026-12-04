import BrunTitchmarsh.SharpGlobalBounds

/-! Audit of the new unsmoothing corollary. Its claimed triangular bound
is false; the exact counterexample and a valid elementary replacement follow. -/
namespace BrunTitchmarsh
open Finset

noncomputable def primeTriangularSum (x h : ℝ) : ℝ :=
  ∑ p ∈ primeInterval x h, (x + h - (p : ℝ))

noncomputable def primeHarmonicSum (x h : ℝ) : ℝ :=
  ∑ p ∈ primeInterval x h, 1 / (p : ℝ)

theorem primeTriangularSum_one_51 : primeTriangularSum 1 51 = 452 := by
  unfold primeTriangularSum
  rw [primeInterval_eq_sdiff (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 51)]
  norm_num only [Nat.floor_natCast, Nat.floor_ofNat, Nat.floor_one, show (1 : ℝ) + 51 = 52 by norm_num]
  have hs : (∑ p ∈ (primesLE 52 \ primesLE 1), (52 - p)) = 452 := by decide
  have he : (∑ p ∈ (primesLE 52 \ primesLE 1), ((52 : ℝ) - p)) =
      ((∑ p ∈ (primesLE 52 \ primesLE 1), (52 - p) : ℕ) : ℝ) := by
    push_cast
    apply sum_congr rfl
    intro p hp
    rw [Nat.cast_sub (mem_primesLE.mp (mem_sdiff.mp hp).1).1]
    norm_num
  rw [he, hs]
  norm_num

theorem primeTriangularSum_counterexample :
    (51 : ℝ)^2 / (Real.log 51 + 121 / 50) < primeTriangularSum 1 51 := by
  rw [primeTriangularSum_one_51]
  have hl : Real.log (32 : ℝ) ≤ Real.log 51 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlog : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
  rw [hlog] at hl
  have ht := log_two_lower
  apply (div_lt_iff₀ (by linarith : 0 < Real.log (51 : ℝ) + 121 / 50)).mpr
  nlinarith

theorem manuscript_triangular_unsmoothing_false :
    ¬ (∀ x h : ℝ, 0 < x → 50 < h →
      primeTriangularSum x h < h^2 / (Real.log h + 121 / 50)) := by
  intro hall
  exact (hall 1 51 (by norm_num) (by norm_num)).asymm primeTriangularSum_counterexample

theorem primeTriangularSum_le_length_mul_count {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    primeTriangularSum x h ≤ h * intervalPrimeCount x h := by
  unfold primeTriangularSum
  calc
    _ ≤ ∑ _p ∈ primeInterval x h, h := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_primeInterval.mp hp).2.1
      linarith
    _ = h * intervalPrimeCount x h := by
      rw [sum_const, nsmul_eq_mul, primeInterval_card_eq_primeCounting_sub hx hh]
      unfold intervalPrimeCount
      ring

theorem primeTriangularSum_lt_of_prime_bound {x h C : ℝ} (hx : 0 ≤ x) (hh : 0 < h)
    (hb : intervalPrimeCount x h < 2 * h / (Real.log h + C)) :
    primeTriangularSum x h < 2 * h^2 / (Real.log h + C) := by
  calc
    _ ≤ h * intervalPrimeCount x h := primeTriangularSum_le_length_mul_count hx hh.le
    _ < h * (2 * h / (Real.log h + C)) := mul_lt_mul_of_pos_left hb hh
    _ = _ := by ring

theorem primeTriangularSum_global_sharp {x h : ℝ} (hx : 0 ≤ x) (hh : 1 < h) :
    primeTriangularSum x h < 2 * h^2 / (Real.log h + globalSharpConstant) :=
  primeTriangularSum_lt_of_prime_bound hx (by linarith) (primeCounting_global_sharp hx hh)

theorem primeHarmonicSum_le_count_div_origin {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    primeHarmonicSum x h ≤ intervalPrimeCount x h / x := by
  unfold primeHarmonicSum
  calc
    _ ≤ ∑ _p ∈ primeInterval x h, 1 / x := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_primeInterval.mp hp).2.1
      exact one_div_le_one_div_of_le hx hp'.le
    _ = intervalPrimeCount x h / x := by
      rw [sum_const, nsmul_eq_mul, primeInterval_card_eq_primeCounting_sub hx.le hh]
      unfold intervalPrimeCount
      ring

theorem primeHarmonicSum_lt_of_prime_bound {x h C : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    (hb : intervalPrimeCount x h < 2 * h / (Real.log h + C)) :
    primeHarmonicSum x h < 2 * h / (x * (Real.log h + C)) := by
  calc
    _ ≤ intervalPrimeCount x h / x := primeHarmonicSum_le_count_div_origin hx hh
    _ < (2 * h / (Real.log h + C)) / x := div_lt_div_of_pos_right hb hx
    _ = _ := by rw [div_div, mul_comm (Real.log h + C) x]

end BrunTitchmarsh
