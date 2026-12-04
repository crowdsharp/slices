import Goldbach.Rung8CoreCount

/-! Refined deletion costs for the longer wheel windows from the ninth source-stage lower endpoint. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung8
namespace Budget
open ArithmeticSupports SelbergCounting LogGridDP LogGridDP.Rung0


theorem root_mass_le_one_nine_six_eight_three (M : ℕ) :
    (∏ p ∈ primes.toFinset, (1+(nu M p : ℝ)))≤19683 := by
  have h := euler_root_mass_le_three_pow M primes.toFinset
  have hcard : primes.toFinset.card = 9 := by decide +kernel
  rw [hcard] at h
  norm_num at h
  exact h

theorem deletion_prime_ge_thirty_seven {N q : ℕ}
    (hq : q ∈ deletionPrimeWindow N primes.toFinset) : 37≤q := by
  have h := mem_deletionPrimeWindow.mp hq
  have hp := h.2.1
  have hlo := h.2.2.1
  have hnot := h.2.2.2
  by_contra hn
  have hhi : q≤36 := by omega
  interval_cases q <;> norm_num [primes] at hp hnot

theorem relative_linear_error (M L : ℕ) (hL : 833333331 ≤ L) :
    (∏ p ∈ primes.toFinset, (1+(nu M p : ℝ)))/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (105667/833333331 : ℝ) := by
  have hd : (32805/176111 : ℝ) ≤ goldbachDensity M primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity M (fun p hp => (primes_valid p hp).2)
  have hden := mul_le_mul (by exact_mod_cast hL : (833333331 : ℝ) ≤ L) hd
    (by norm_num : (0 : ℝ) ≤ 32805/176111) (Nat.cast_nonneg L)
  apply (div_le_div_of_nonneg_right (root_mass_le_one_nine_six_eight_three M) (core_denominator_pos M L (by omega)).le).trans
  apply (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 19683)
    (by norm_num : (0 : ℝ) < 833333331*(32805/176111)) hden).trans
  norm_num


theorem linear_cost (M L q k : ℕ) (hL : 833333331 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      1/(q^k : ℕ)+(105667/833333331 : ℝ) := by
  have hp : ∀ p ∈ primes.toFinset, 5 ≤ p := by simpa using (fun p hp => (primes_valid p hp).2)
  exact (capped_linear_normalized M L q k hp (by omega) hq W).trans
    (add_le_add_left (relative_linear_error M L hL) _)

theorem bare_cost (M L q k : ℕ) (hL : 833333331 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (176111/32805 : ℝ)*(1/(q^k : ℕ)+1/833333331) := by
  have hp : ∀ p ∈ primes.toFinset, 5 ≤ p := by simpa using (fun p hp => (primes_valid p hp).2)
  have hd : (32805/176111 : ℝ) ≤ goldbachDensity M primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity M hp
  have hi : (1 : ℝ)/(L : ℝ) ≤ 1/833333331 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL)
  apply (capped_bare_normalized M L q k hp (by omega) hq W).trans
  apply (div_le_div_of_nonneg_right (add_le_add_left hi _) (goldbachDensity_pos M hp).le).trans
  have h := div_le_div_of_nonneg_left
    (by positivity : (0 : ℝ) ≤ 1/(q^k : ℕ)+1/833333331) (by norm_num : (0 : ℝ) < 32805/176111) hd
  convert h using 1
  ring

theorem combined_cost (M L q k : ℕ) (hL : 833333331 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      min (1/(q^k : ℕ)+(105667/833333331 : ℝ)) ((176111/32805 : ℝ)*(1/(q^k : ℕ)+1/833333331)) :=
  le_min (linear_cost M L q k hL hq W) (bare_cost M L q k hL hq W)

theorem richert_budget_normalized (M L : ℕ) (hL : 833333331 ≤ L) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) (A : ℝ) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset Q L A W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (∑ q ∈ Q, richertWeight A q/(q : ℝ))+
        (105667/833333331 : ℝ)*(∑ q ∈ Q, richertWeight A q) := by
  rw [cappedRichertBudget,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have h := mul_le_mul_of_nonneg_left
    (linear_cost M L q 1 hL (hQ q hq) (W q)) (richertWeight_nonneg A q)
  simp only [pow_one] at h
  convert h using 1 <;> ring

end Budget
end Rung8
end SourcePower
end Goldbach
