import Goldbach.Core17Targets

/-! A larger fixed core {5,7,11,13,17,19,23}, counted by full inclusion-exclusion. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
open ArithmeticSupports SelbergCounting LogDP

def primes : List ℕ := [5,7,11,13,17,19,23]

theorem primes_valid : ∀ p ∈ primes.toFinset, p.Prime ∧ 5 ≤ p := by decide +kernel

theorem density_exact : sieveDensity primes.toFinset = (1215/5681 : ℝ) := by norm_num [sieveDensity,primes]

theorem density_lower (M : ℕ) : (1215/5681 : ℝ) ≤ goldbachDensity M primes.toFinset := by
  rw [← density_exact]
  exact sieveDensity_le_goldbachDensity M (fun p hp => (primes_valid p hp).2)

theorem root_mass_upper (M : ℕ) : (∏ p ∈ primes.toFinset, (1+(nu M p : ℝ))) ≤ 2187 := by
  have h := euler_root_mass_le_three_pow M primes.toFinset
  norm_num [primes] at h ⊢
  exact h

theorem wheel_coprime_six : ∀ p ∈ primes.toFinset, Nat.Coprime 6 p := by decide +kernel

theorem wheel_coprime_two : ∀ p ∈ primes.toFinset, Nat.Coprime 2 p := by decide +kernel

theorem core_denominator_lower (M L : ℕ) (hL : 33330000 ≤ L) :
    (33330000*(1215/5681) : ℝ) ≤ (L : ℝ)*goldbachDensity M primes.toFinset :=
  mul_le_mul (by exact_mod_cast hL) (density_lower M) (by norm_num) (Nat.cast_nonneg L)

theorem core_denominator_pos (M L : ℕ) (hL : 33330000 ≤ L) :
    0 < (L : ℝ)*goldbachDensity M primes.toFinset :=
  lt_of_lt_of_le (by norm_num) (core_denominator_lower M L hL)

theorem relative_core_error (M L : ℕ) (hL : 33330000 ≤ L) :
    2187/((L : ℝ)*goldbachDensity M primes.toFinset) ≤ (31/100000 : ℝ) := by
  have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2187)
    (by norm_num : (0 : ℝ) < 33330000*(1215/5681)) (core_denominator_lower M L hL)
  exact h.trans (by norm_num)

theorem core_survivor_lower (M c d r L : ℕ)
    (hc : ∀ p ∈ primes.toFinset, c.Coprime p) (hd : ∀ p ∈ primes.toFinset, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ M) :
    (L : ℝ)*goldbachDensity M primes.toFinset-2187 ≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad M c d r) : ℝ) := by
  have h := scaled_product_linear_discrepancy M c d r L
    (fun p hp => (primes_valid p hp).1) hc hd hw
  have he := root_mass_upper M
  have hl := (abs_le.mp h).1
  linarith

theorem normalized_core_survivor_lower (M c d r L : ℕ) (hL : 33330000 ≤ L)
    (hc : ∀ p ∈ primes.toFinset, c.Coprime p) (hd : ∀ p ∈ primes.toFinset, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ M) :
    (99969/100000 : ℝ) ≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad M c d r) : ℝ)/
        ((L : ℝ)*goldbachDensity M primes.toFinset) := by
  have hD := core_denominator_pos M L hL
  have h := div_le_div_of_nonneg_right (core_survivor_lower M c d r L hc hd hw) hD.le
  rw [sub_div,div_self hD.ne'] at h
  have he := relative_core_error M L hL
  linarith

theorem deletion_prime_ge_twentynine {N q : ℕ} (hq : q ∈ deletionPrimeWindow N primes.toFinset) : 29 ≤ q := by
  have h := mem_deletionPrimeWindow.mp hq
  by_contra hn
  have hlo := h.2.2.1
  have hhi : q ≤ 28 := by omega
  have hp := h.2.1
  have hnot := h.2.2.2
  interval_cases q <;> norm_num [primes] at hp hnot

end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
