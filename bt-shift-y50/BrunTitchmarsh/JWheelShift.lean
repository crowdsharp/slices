import BrunTitchmarsh.JWheelConstant
import Mathlib.Data.Nat.Factorization.Induction

/-! The finite prime correction for every positive wheel, including repeated factors. -/
namespace BrunTitchmarsh
open Finset Filter Topology

theorem sieveSupport_mul_prime_of_dvd (M W : ℕ) {p : ℕ} (hc : p ∣ M) :
    sieveSupport (M * p) W = sieveSupport M W := by
  ext n
  simp only [mem_sieveSupport, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨hW, hs, hM, _⟩
    exact ⟨hW, hs, hM⟩
  · rintro ⟨hW, hs, hM⟩
    exact ⟨hW, hs, hM, Nat.Coprime.of_dvd_right hc hM⟩

theorem jSum_mul_prime_of_dvd (M : ℕ) {p : ℕ} (hc : p ∣ M) (X : ℝ) :
    jSum (M * p) X = jSum M X := by
  simp only [jSum, sieveSupport_mul_prime_of_dvd M _ hc]

theorem primeFactors_mul_of_dvd {M p : ℕ} (hM : M ≠ 0) (hp : p ≠ 0) (hc : p ∣ M) :
    (M * p).primeFactors = M.primeFactors := by
  rw [Nat.primeFactors_mul hM hp]
  exact union_eq_left.mpr (Nat.primeFactors_mono hc hM)

theorem density_mul_prime_of_dvd {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : p ∣ M) :
    density (M * p) = density M := by
  rw [density_eq_prime_product (Nat.mul_pos hM hp.pos).ne',
    density_eq_prime_product hM.ne', primeFactors_mul_of_dvd hM.ne' hp.ne_zero hc]

theorem jLogConstant_mul_prime_of_dvd {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : p ∣ M) :
    jLogConstant (M * p) = jLogConstant M := by
  apply jLogConstant_eq_of_tendsto (Nat.mul_pos hM hp.pos)
  simpa only [jSum_mul_prime_of_dvd M hc, density_mul_prime_of_dvd hM hp hc] using
    tendsto_jSum_sub_log hM

theorem jLogShift_mul_prime_of_dvd {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : p ∣ M) :
    jLogShift (M * p) = jLogShift M := by
  simp only [jLogShift, jLogConstant_mul_prime_of_dvd hM hp hc, density_mul_prime_of_dvd hM hp hc]

/-- All dependence on the wheel is the finite prime correction in the manuscript. -/
theorem jLogShift_eq_prime_sum {M : ℕ} (hM : 0 < M) :
    jLogShift M = jLogShift 1 + ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ) := by
  have hall : ∀ M : ℕ, 0 < M →
      jLogShift M = jLogShift 1 + ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ) := by
    apply induction_on_primes
    · intro h
      omega
    · intro _
      simp
    · intro p a hp ih hpa
      have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hpa)
      rw [Nat.mul_comm p a]
      by_cases hc : p ∣ a
      · rw [jLogShift_mul_prime_of_dvd ha hp hc, primeFactors_mul_of_dvd ha.ne' hp.ne_zero hc]
        exact ih ha
      · have hn : p ∉ a.primeFactors := fun h => hc (Nat.dvd_of_mem_primeFactors h)
        rw [jLogShift_delete_prime ha hp hc, Nat.primeFactors_mul ha.ne' hp.ne_zero,
          hp.primeFactors, union_comm, ← insert_eq, sum_insert hn, ih ha]
        ring
  exact hall M hM

theorem jLogConstant_eq_prime_sum {M : ℕ} (hM : 0 < M) :
    jLogConstant M = density M * (jConstant 1 + Real.eulerMascheroniConstant +
      ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ)) := by
  have h := jLogShift_eq_prime_sum hM
  rw [jLogShift_one, jLogShift] at h
  exact (div_eq_iff (ne_of_gt (density_pos hM))).mp h |>.trans (mul_comm _ _)

theorem jConstant_eq_prime_sum {M : ℕ} (hM : 0 < M) :
    jConstant M = density M * (jConstant 1 + ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ)) := by
  have h := jLogConstant_eq_prime_sum hM
  rw [jLogConstant] at h
  nlinarith

/-- Enlarging the set of wheel primes cannot decrease the normalized shift. -/
theorem jLogShift_mono_dvd {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M ∣ N) :
    jLogShift M ≤ jLogShift N := by
  rw [jLogShift_eq_prime_sum hM, jLogShift_eq_prime_sum hN]
  apply add_le_add_right
  apply sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hMN hN.ne')
  intro p hp _
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    (Nat.cast_nonneg p)

/-- The normalized logarithmic shift for the progression wheel lcm(k,210)
is at least the shift for 210. Evaluation of the base constant is separate. -/
theorem jLogShift_lcm_210 {k : ℕ} (hk : 0 < k) :
    jLogShift 210 ≤ jLogShift (Nat.lcm k 210) :=
  jLogShift_mono_dvd (by norm_num) (Nat.lcm_pos hk (by norm_num)) (Nat.dvd_lcm_right k 210)

end BrunTitchmarsh
