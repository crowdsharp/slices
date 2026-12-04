import Goldbach.WeightedPrimePowerDeletion
import Goldbach.WeightedCounting

/-! Exact finite-prime representation of the existing Richert penalty.
Coverage concerns only factors with a positive logarithmic penalty. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach

def richertWeight (A : ℝ) (p : ℕ) : ℝ := max 0 (1-Real.log p/A)

theorem richertWeight_nonneg (A : ℝ) (p : ℕ) : 0 ≤ richertWeight A p := le_max_left _ _

theorem richertWeight_eq_zero_of_log_ge {A : ℝ} (hA : 0 < A) {p : ℕ}
    (hp : A ≤ Real.log p) : richertWeight A p = 0 := by
  apply max_eq_left
  have h : 1 ≤ Real.log p/A := (le_div_iff₀ hA).mpr (by simpa using hp)
  linarith

theorem richert_eq_prime_divisibility_sum (A : ℝ) {n : ℕ} (hn : n ≠ 0)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hzero : ∀ p ∈ n.primeFactors, p ∉ Q → richertWeight A p = 0) :
    richert A n = ∑ p ∈ Q, if p ∣ n then richertWeight A p else 0 := by
  have he : Q.filter (fun p => p ∣ n) = n.primeFactors ∩ Q := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hpQ,hpn⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨hQ p hpQ,hpn,hn⟩,hpQ⟩
    · rintro ⟨hp,hpQ⟩
      exact ⟨hpQ,Nat.dvd_of_mem_primeFactors hp⟩
  rw [← Finset.sum_filter, he]
  change (∑ p ∈ n.primeFactors, richertWeight A p) = _
  symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro p hp hnQ
  exact hzero p hp (fun hpQ => hnQ (Finset.mem_inter.mpr ⟨hp,hpQ⟩))

theorem richert_eq_prime_divisibility_sum_of_cover {A : ℝ} (hA : 0 < A)
    {n : ℕ} (hn : n ≠ 0) {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ p ∈ n.primeFactors, Real.log p < A → p ∈ Q) :
    richert A n = ∑ p ∈ Q, if p ∣ n then richertWeight A p else 0 := by
  apply richert_eq_prime_divisibility_sum A hn hQ
  intro p hp hpQ
  apply richertWeight_eq_zero_of_log_ge hA
  exact le_of_not_gt (fun h => hpQ (hcover p hp h))

namespace SelbergCounting
open ArithmeticSupports

theorem survivor_component_not_mem (N c d r : ℕ) (T P : Finset ℕ) {t q : ℕ}
    (ht : t ∈ survivorSet T P (productBad N c d r))
    (hq : q ∣ d*t+r ∨ q ∣ N-c*(d*t+r)) : q ∉ P := by
  have havoid := (Finset.mem_filter.mp ht).2
  intro hqP
  apply havoid q hqP
  rcases hq with hq | hq
  · exact dvd_mul_of_dvd_left hq _
  · exact dvd_mul_of_dvd_right hq _

theorem richert_left_survivor_eq (N c d r : ℕ) (T P : Finset ℕ) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) {A : ℝ} (hA : 0 < A) {t : ℕ}
    (ht : t ∈ survivorSet T P (productBad N c d r)) (ha : d*t+r ≠ 0)
    (hcover : ∀ p ∈ (d*t+r).primeFactors, Real.log p < A → p ∈ P ∪ Q) :
    richert A (d*t+r) = ∑ q ∈ Q, if q ∣ d*t+r then richertWeight A q else 0 := by
  apply richert_eq_prime_divisibility_sum_of_cover hA ha hQ
  intro p hp hlog
  rcases Finset.mem_union.mp (hcover p hp hlog) with hpP | hpQ
  · exact False.elim (survivor_component_not_mem N c d r T P ht
      (Or.inl (Nat.dvd_of_mem_primeFactors hp)) hpP)
  · exact hpQ

theorem richert_right_survivor_eq (N c d r : ℕ) (T P : Finset ℕ) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) {A : ℝ} (hA : 0 < A) {t : ℕ}
    (ht : t ∈ survivorSet T P (productBad N c d r)) (hb : N-c*(d*t+r) ≠ 0)
    (hcover : ∀ p ∈ (N-c*(d*t+r)).primeFactors, Real.log p < A → p ∈ P ∪ Q) :
    richert A (N-c*(d*t+r)) = ∑ q ∈ Q, if q ∣ N-c*(d*t+r) then richertWeight A q else 0 := by
  apply richert_eq_prime_divisibility_sum_of_cover hA hb hQ
  intro p hp hlog
  rcases Finset.mem_union.mp (hcover p hp hlog) with hpP | hpQ
  · exact False.elim (survivor_component_not_mem N c d r T P ht
      (Or.inr (Nat.dvd_of_mem_primeFactors hp)) hpP)
  · exact hpQ

end SelbergCounting
end Goldbach
