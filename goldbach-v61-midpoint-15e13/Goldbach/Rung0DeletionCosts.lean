import Goldbach.Rung0WheelCount
import Goldbach.Rung0FiniteLevels
import Goldbach.GridDeletionBounds

/-! Uniform numerical one-component deletion costs on the first support.
The finite weighted sum is still an explicit remaining certificate. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting LogDP

theorem root_mass_le_nine (M : ℕ) : (∏ p ∈ primes.toFinset, (1+(nu M p : ℝ))) ≤ 9 := by
  have h := euler_root_mass_le_three_pow M primes.toFinset
  norm_num [primes] at h ⊢
  exact h

theorem relative_linear_deletion_error (M L : ℕ) (hL : 83331 ≤ L) :
    (∏ p ∈ primes.toFinset, (1+(nu M p : ℝ)))/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (253/1000000 : ℝ) := by
  apply (div_le_div_of_nonneg_right (root_mass_le_nine M) (core_denominator_pos M L hL).le).trans
  apply (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9)
    (by norm_num : (0 : ℝ) < 83331*(428571428571428/1000000000000000))
    (core_denominator_lower M L hL)).trans
  norm_num

theorem linear_deletion_cost (M L q k : ℕ) (hL : 83331 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      1/(q^k : ℕ)+(253/1000000 : ℝ) := by
  have hp : ∀ p ∈ primes.toFinset, 5 ≤ p := by simpa using (fun p hp => (primes_valid p hp).2)
  exact (capped_linear_normalized M L q k hp (by omega) hq W).trans
    (add_le_add_left (relative_linear_deletion_error M L hL) _)

theorem bare_deletion_cost (M L q k : ℕ) (hL : 83331 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (7/3 : ℝ)*(1/(q^k : ℕ)+1/83331) := by
  have hp : ∀ p ∈ primes.toFinset, 5 ≤ p := by simpa using (fun p hp => (primes_valid p hp).2)
  have hd : (3/7 : ℝ) ≤ goldbachDensity M primes.toFinset := by
    rw [← density_exact]
    exact sieveDensity_le_goldbachDensity M hp
  have hi : (1 : ℝ)/(L : ℝ) ≤ 1/83331 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL)
  apply (capped_bare_normalized M L q k hp (by omega) hq W).trans
  apply (div_le_div_of_nonneg_right (add_le_add_left hi _) (goldbachDensity_pos M hp).le).trans
  have h := div_le_div_of_nonneg_left
    (by positivity : (0 : ℝ) ≤ 1/(q^k : ℕ)+1/83331) (by norm_num : (0 : ℝ) < 3/7) hd
  convert h using 1
  ring

theorem combined_deletion_cost (M L q k : ℕ) (hL : 83331 ≤ L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M primes.toFinset L q k W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      min (1/(q^k : ℕ)+(253/1000000 : ℝ)) ((7/3 : ℝ)*(1/(q^k : ℕ)+1/83331)) :=
  le_min (linear_deletion_cost M L q k hL hq W) (bare_deletion_cost M L q k hL hq W)

theorem middle_selberg_error (M L q : ℕ) (hL : 83331 ≤ L) (hlo : 156 ≤ q) (hhi : q ≤ 1600) :
    (goldbachUpsilon M primes.toFinset (Wq q))^2/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (706/1000000 : ℝ) := by
  have hc := middle_deletion_certificate hlo hhi
  have hw := middle_deletion_levels hlo hhi
  have h := single_selberg_error_normalized M L (by simpa using primes_valid) (by omega)
    (by linarith : 1 ≤ Wq q) (by norm_num : (0 : ℝ) < 31/35)
    (le_of_eq hc.1.symm) (le_of_eq hc.2) (local_loss_upper M)
  rw [density_exact,rmax_ticks] at h
  apply h.trans
  apply (div_le_div_of_nonneg_left (by norm_num [scale])
    (by norm_num : (0 : ℝ) < 83331) (by exact_mod_cast hL)).trans
  norm_num [scale]

theorem richert_budget_normalized (M L : ℕ) (hL : 83331 ≤ L) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) (A : ℝ) (W : ℕ → ℝ) :
    cappedRichertBudget M primes.toFinset Q L A W/((L : ℝ)*goldbachDensity M primes.toFinset) ≤
      (∑ q ∈ Q, richertWeight A q/(q : ℝ))+
        (253/1000000 : ℝ)*(∑ q ∈ Q, richertWeight A q) := by
  rw [cappedRichertBudget,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have h := mul_le_mul_of_nonneg_left
    (linear_deletion_cost M L q 1 hL (hQ q hq) (W q)) (richertWeight_nonneg A q)
  simp only [pow_one] at h
  convert h using 1 <;> ring

theorem left_event_normalized (M c d r L q k : ℕ) (hL : 83331 ≤ L)
    (hq : q.Prime) (hk : 0 < k) (hqp : q ∉ primes.toFinset) (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ primes.toFinset, c.Coprime p) (hd : ∀ p ∈ primes.toFinset, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ M) :
    (survivorCount (Finset.range L) primes.toFinset (fun t => q^k ∣ d*t+r) (productBad M c d r) : ℝ)/
      ((L : ℝ)*goldbachDensity M primes.toFinset) ≤ 1/(q^k : ℕ)+(253/1000000 : ℝ) := by
  have h := left_prime_power_capped_bound M c d r L (by simpa using primes_valid)
    (W := 1) (by norm_num) hq hk hqp hcq hdq hc hd hw
  exact (div_le_div_of_nonneg_right h (core_denominator_pos M L hL).le).trans
    (linear_deletion_cost M L q k hL hq.pos 1)

theorem right_event_normalized (M c d r L q k : ℕ) (hL : 83331 ≤ L)
    (hq : q.Prime) (hk : 0 < k) (hqp : q ∉ primes.toFinset) (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ primes.toFinset, c.Coprime p) (hd : ∀ p ∈ primes.toFinset, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ M) :
    (survivorCount (Finset.range L) primes.toFinset (fun t => q^k ∣ M-c*(d*t+r)) (productBad M c d r) : ℝ)/
      ((L : ℝ)*goldbachDensity M primes.toFinset) ≤ 1/(q^k : ℕ)+(253/1000000 : ℝ) := by
  have h := right_prime_power_capped_bound M c d r L (by simpa using primes_valid)
    (W := 1) (by norm_num) hq hk hqp hcq hdq hc hd hw
  exact (div_le_div_of_nonneg_right h (core_denominator_pos M L hL).le).trans
    (linear_deletion_cost M L q k hL hq.pos 1)

end Rung0
end LogGridDP
end Goldbach
