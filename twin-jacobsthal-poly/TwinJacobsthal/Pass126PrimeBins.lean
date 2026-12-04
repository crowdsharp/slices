import TwinJacobsthal.Pass126PrefixMajorant
import TwinJacobsthal.MertensLogCorrection

/-! Exact half-open prime bins and finite weighted reciprocal-prime sums. -/
namespace TwinJacobsthal.Pass126
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def primeBin (a b : ℝ) : Finset ℕ := (⌈b⌉₊).primesBelow \ (⌈a⌉₊).primesBelow
def primeBinMass (a b : ℝ) : ℝ := ∑ p ∈ primeBin a b, 2 / (p : ℝ)

theorem mem_primeBin {a b : ℝ} {p : ℕ} :
    p ∈ primeBin a b ↔ p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b := by
  simp only [primeBin, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.lt_ceil]
  constructor
  · rintro ⟨⟨hp, hprime⟩, ha⟩
    exact ⟨hprime, le_of_not_gt (fun h => ha ⟨h, hprime⟩), hp⟩
  · rintro ⟨hprime, ha, hb⟩
    exact ⟨⟨hb, hprime⟩, fun h => (not_lt_of_ge ha) h.1⟩

theorem primeBinMass_nonneg (a b : ℝ) : 0 ≤ primeBinMass a b :=
  Finset.sum_nonneg (fun _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem primeBinMass_eq_difference {a b : ℝ} (hab : a ≤ b) :
    primeBinMass a b = 2 * (primeReciprocalSum b - primeReciprocalSum a) := by
  have hsub : (⌈a⌉₊).primesBelow ⊆ (⌈b⌉₊).primesBelow := by
    intro p hp
    obtain ⟨hp, hprime⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨hp.trans_le (Nat.ceil_mono hab), hprime⟩
  rw [primeReciprocalSum_eq_sum_primes, primeReciprocalSum_eq_sum_primes,
    ← Finset.sum_sdiff_eq_sub hsub]
  simp only [primeBinMass, primeBin, Finset.mul_sum, mul_one_div]

theorem weighted_prime_bins_error (w cut : ℕ → ℝ) (n : ℕ) (c eps : ℝ)
    (hcut : ∀ k ≤ n, cut (k + 1) ≤ cut k)
    (he : ∀ k ≤ n + 1,
      |2 * primeReciprocalSum (cut k) - 2 * Real.log (Real.log (cut k)) - c| ≤ eps) :
    |(∑ k ∈ Finset.range (n + 1), w k * primeBinMass (cut (k + 1)) (cut k)) -
      (∑ k ∈ Finset.range (n + 1), w k *
        (2 * (Real.log (Real.log (cut k)) - Real.log (Real.log (cut (k + 1))))))| ≤
      eps * variationCost w n := by
  have hh := cumulative_weighted_error w (fun k => -(2 * primeReciprocalSum (cut k)))
    (fun k => -(2 * Real.log (Real.log (cut k)))) n (-c) eps (by
      intro k hk
      convert he k hk using 1
      rw [show -(2 * primeReciprocalSum (cut k)) - -(2 * Real.log (Real.log (cut k))) - -c =
        -(2 * primeReciprocalSum (cut k) - 2 * Real.log (Real.log (cut k)) - c) by ring, abs_neg])
  convert hh using 1
  congr 2
  · apply Finset.sum_congr rfl
    intro k hk
    rw [primeBinMass_eq_difference (hcut k (by have := Finset.mem_range.mp hk; omega))]
    ring
  · apply Finset.sum_congr rfl
    intro k hk
    ring

theorem weighted_prime_bins_upper (w cut : ℕ → ℝ) (n : ℕ) (c eps : ℝ)
    (hcut : ∀ k ≤ n, cut (k + 1) ≤ cut k)
    (he : ∀ k ≤ n + 1,
      |2 * primeReciprocalSum (cut k) - 2 * Real.log (Real.log (cut k)) - c| ≤ eps) :
    (∑ k ∈ Finset.range (n + 1), w k * primeBinMass (cut (k + 1)) (cut k)) ≤
      (∑ k ∈ Finset.range (n + 1), w k *
        (2 * (Real.log (Real.log (cut k)) - Real.log (Real.log (cut (k + 1)))))) +
      eps * variationCost w n := by
  have hh := (abs_le.mp (weighted_prime_bins_error w cut n c eps hcut he)).2
  linarith

end
end TwinJacobsthal.Pass126
