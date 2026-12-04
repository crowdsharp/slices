import Goldbach.FiniteReciprocalTails

/-! Distinct prime divisors consume a logarithmic budget. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

theorem prime_divisor_product_dvd (Q : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (hQ : ∀ q ∈ Q, q.Prime) (hdiv : ∀ q ∈ Q, q ∣ N) :
    (∏ q ∈ Q, q) ∣ N := by
  have hsub : Q ⊆ N.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨hQ q hq, hdiv q hq, hN.ne'⟩
  exact (Finset.prod_dvd_prod_of_subset Q N.primeFactors id hsub).trans
    (Nat.prod_primeFactors_dvd N)

theorem cutoff_pow_prime_divisor_card_le (Q : Finset ℕ) {N z : ℕ} (hN : 0 < N)
    (hQ : ∀ q ∈ Q, q.Prime) (hdiv : ∀ q ∈ Q, q ∣ N)
    (hQz : ∀ q ∈ Q, z ≤ q) : z^Q.card ≤ N := by
  calc
    _ = ∏ _q ∈ Q, z := (Finset.prod_const z).symm
    _ ≤ ∏ q ∈ Q, q := Finset.prod_le_prod' hQz
    _ ≤ N := Nat.le_of_dvd hN (prime_divisor_product_dvd Q hN hQ hdiv)

theorem prime_divisor_card_mul_log_le (Q : Finset ℕ) {N z : ℕ}
    (hN : 0 < N) (hz : 1 < z) (hQ : ∀ q ∈ Q, q.Prime)
    (hdiv : ∀ q ∈ Q, q ∣ N) (hQz : ∀ q ∈ Q, z ≤ q) :
    (Q.card : ℝ)*Real.log z ≤ Real.log N := by
  have hpow : (z : ℝ)^Q.card ≤ (N : ℝ) := by
    exact_mod_cast cutoff_pow_prime_divisor_card_le Q hN hQ hdiv hQz
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos hz0 Q.card) hpow

theorem prime_divisor_card_le_log_ratio (Q : Finset ℕ) {N z : ℕ}
    (hN : 0 < N) (hz : 1 < z) (hQ : ∀ q ∈ Q, q.Prime)
    (hdiv : ∀ q ∈ Q, q ∣ N) (hQz : ∀ q ∈ Q, z ≤ q) :
    (Q.card : ℝ) ≤ Real.log N/Real.log z := by
  have hlog : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast hz)
  exact (le_div_iff₀ hlog).mpr (prime_divisor_card_mul_log_le Q hN hz hQ hdiv hQz)

theorem prime_divisor_reciprocal_sum_le (Q : Finset ℕ) {N z : ℕ}
    (hN : 0 < N) (hz : 1 < z) (hQ : ∀ q ∈ Q, q.Prime)
    (hdiv : ∀ q ∈ Q, q ∣ N) (hQz : ∀ q ∈ Q, z ≤ q) :
    (∑ q ∈ Q, 1/(q : ℝ)) ≤ (Real.log N/Real.log z)/z := by
  exact (finite_reciprocal_sum_le_card_div Q z (by omega) hQz).trans
    (div_le_div_of_nonneg_right (prime_divisor_card_le_log_ratio Q hN hz hQ hdiv hQz)
      (Nat.cast_nonneg z))

theorem prime_divisor_linear_cost_bound (Q : Finset ℕ) (L : ℕ) {N z : ℕ}
    (hN : 0 < N) (hz : 1 < z) (hQ : ∀ q ∈ Q, q.Prime)
    (hdiv : ∀ q ∈ Q, q ∣ N) (hQz : ∀ q ∈ Q, z ≤ q) :
    (∑ q ∈ Q, ((L : ℝ)/q+1)) ≤ ((L : ℝ)/z+1)*(Real.log N/Real.log z) := by
  have hs := finite_reciprocal_sum_le_card_div Q z (by omega) hQz
  have hc := prime_divisor_card_le_log_ratio Q hN hz hQ hdiv hQz
  have he : (∑ q ∈ Q, ((L : ℝ)/q+1)) =
      (L : ℝ)*(∑ q ∈ Q, 1/(q : ℝ))+(Q.card : ℝ) := by
    simp only [div_eq_mul_inv, one_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    _ ≤ (L : ℝ)*((Q.card : ℝ)/z)+Q.card := by
      rw [he]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L)) _
    _ = ((L : ℝ)/z+1)*Q.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- Using the product of the actual primes makes the empty-set budget zero. -/
theorem prime_set_linear_cost_bound (Q : Finset ℕ) (L : ℕ) {z : ℕ}
    (hz : 1 < z) (hQ : ∀ q ∈ Q, q.Prime) (hQz : ∀ q ∈ Q, z ≤ q) :
    (∑ q ∈ Q, ((L : ℝ)/q+1)) ≤
      ((L : ℝ)/z+1)*(Real.log (∏ q ∈ Q, q : ℕ)/Real.log z) := by
  apply prime_divisor_linear_cost_bound Q L
    (Finset.prod_pos (fun q hq => (hQ q hq).pos)) hz hQ
    (fun q hq => Finset.dvd_prod_of_mem id hq) hQz

theorem prime_divisor_product_log_le (Q : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (hQ : ∀ q ∈ Q, q.Prime) (hdiv : ∀ q ∈ Q, q ∣ N) :
    Real.log (∏ q ∈ Q, q : ℕ) ≤ Real.log N := by
  have hp := Finset.prod_pos (fun q hq => (hQ q hq).pos)
  have hle := Nat.le_of_dvd hN (prime_divisor_product_dvd Q hN hQ hdiv)
  apply Real.log_le_log
  · exact_mod_cast hp
  · exact_mod_cast hle

end SelbergCounting
end Goldbach
