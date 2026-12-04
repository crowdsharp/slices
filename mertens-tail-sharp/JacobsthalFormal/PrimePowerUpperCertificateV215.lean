import JacobsthalFormal.PrimePowerUpperV215
import JacobsthalFormal.PrimePowerUpperLogsV215
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace JacobsthalFormal

/-- The selected primes and exponents are only a convenience; the preceding theorem
allows any finite selection and never discards the exact floor saving. -/
def primePowerUpperPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}

theorem primePowerUpperPrimes_valid : ∀ p ∈ primePowerUpperPrimes, p.Prime ∧ p ≤ 47 := by
  decide +kernel

noncomputable section

def primePowerLogLower (p : ℕ) : ℚ :=
  if p=2 then 693147/1000000 else
  if p=3 then 1098612/1000000 else
  if p=5 then 1609437/1000000 else
  if p=7 then 1945910/1000000 else
  if p=11 then 2397895/1000000 else
  if p=13 then 2564949/1000000 else
  if p=17 then 2833213/1000000 else
  if p=19 then 2944438/1000000 else
  if p=23 then 3135494/1000000 else
  if p=29 then 3367295/1000000 else
  if p=31 then 3433987/1000000 else
  if p=37 then 3610917/1000000 else
  if p=41 then 3713572/1000000 else
  if p=43 then 3761200/1000000 else
  if p=47 then 3850147/1000000 else
  0

theorem primePowerLogLower_le {p : ℕ} (hp : p ∈ primePowerUpperPrimes) :
    (primePowerLogLower p:ℝ) ≤ Real.log p := by
  simp only [primePowerUpperPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [primePowerLogLower] using primePowerUpperLog2_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog3_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog5_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog7_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog11_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog13_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog17_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog19_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog23_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog29_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog31_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog37_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog41_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog43_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog47_bounds.1

theorem primePowerUpperMass_lower : (7309/10000:ℝ) ≤ primePowerSelectedMass primePowerUpperPrimes 6 := by
  have hsum : (∑ p ∈ primePowerUpperPrimes, ∑ j ∈ Finset.Ico 2 (6+2),
      (primePowerLogLower p:ℝ)/(p:ℝ)^j) ≤ primePowerSelectedMass primePowerUpperPrimes 6 := by
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro j hj
    exact div_le_div_of_nonneg_right (primePowerLogLower_le hp) (by positivity)
  have hq : (7309/10000:ℚ) ≤ ∑ p ∈ primePowerUpperPrimes, ∑ j ∈ Finset.Ico 2 (6+2),
      primePowerLogLower p/(p:ℚ)^j := by decide +kernel
  have hr : (7309/10000:ℝ) ≤ ∑ p ∈ primePowerUpperPrimes, ∑ j ∈ Finset.Ico 2 (6+2),
      (primePowerLogLower p:ℝ)/(p:ℝ)^j := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_div, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hh
  exact hr.trans hsum

theorem primePowerLogUpper_ge {p : ℕ} (hp : p ∈ primePowerUpperPrimes) :
    Real.log p ≤ ((primePowerLogLower p+1/1000000:ℚ):ℝ) := by
  simp only [primePowerUpperPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := primePowerUpperLog2_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog3_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog5_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog7_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog11_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog13_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog17_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog19_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog23_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog29_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog31_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog37_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog41_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog43_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog47_bounds.2
    norm_num [primePowerLogLower] at *
    exact h

theorem primePowerUpperCost_upper : primePowerSelectedCost primePowerUpperPrimes 6 ≤ 246 := by
  have hs := Finset.sum_le_sum (fun p (hp : p ∈ primePowerUpperPrimes) => primePowerLogUpper_ge hp)
  have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 6)
  have hq : (6:ℚ)*(∑ p ∈ primePowerUpperPrimes, (primePowerLogLower p+1/1000000)) ≤ 246 := by decide +kernel
  have hr : (6:ℝ)*(∑ p ∈ primePowerUpperPrimes, ((primePowerLogLower p+1/1000000:ℚ):ℝ)) ≤ 246 := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_ofNat, Rat.cast_add, Rat.cast_div, Rat.cast_one] using hh
  exact hm.trans hr

theorem primePowerUpper_log4 : Real.log 4 ≤ (13863/10000:ℝ) := by
  have h := primePowerUpperLog4_bounds.2
  linarith

theorem primePowerUpper_log36288 : Real.log 36288 ≤ (21/2:ℝ) := by
  have h := primePowerUpperLog36288_bounds.2
  linarith

/-- Global, unconditional weighted-prime improvement beyond the certified harmonic horizon. -/
theorem prime_weighted_sum_upper_tail {n : ℕ} (hn : 36288 ≤ n) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ) - 337/1000 := by
  have hP : ∀ p ∈ primePowerUpperPrimes, p.Prime ∧ p ≤ n := by
    intro p hp
    have h := primePowerUpperPrimes_valid p hp
    exact ⟨h.1, by omega⟩
  have hu := prime_weighted_sum_upper_selected (by omega : 1 ≤ n) hP 6
  have hnR : (36288:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have he := prime_weighted_endpoint_antitone (by norm_num : (1:ℝ) ≤ 36288) hnR
  have he' : (Real.log (n:ℝ)+1)/(n:ℝ) ≤ (23/2:ℝ)/36288 := by
    exact he.trans (div_le_div_of_nonneg_right (by have := primePowerUpper_log36288; linarith) (by norm_num))
  have hc : primePowerSelectedCost primePowerUpperPrimes 6/(n:ℝ) ≤ (246:ℝ)/36288 := by
    calc
      _ ≤ 246/(n:ℝ) := div_le_div_of_nonneg_right primePowerUpperCost_upper hn0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
  have hm := primePowerUpperMass_lower
  have hl := primePowerUpper_log4
  rw [add_div] at hu
  linarith

theorem prime_weighted_sum_upper_sub_third {n : ℕ} (hn : 36288 ≤ n) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ) - 1/3 := by
  have h := prime_weighted_sum_upper_tail hn
  linarith
end
end JacobsthalFormal
