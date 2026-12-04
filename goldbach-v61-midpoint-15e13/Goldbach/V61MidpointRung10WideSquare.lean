import Goldbach.V61MidpointRung10Deletion
import Goldbach.V61MidpointSquarePrime3000

/-! On the longer centered intervals the small square-prime charges can
use the exact prime list below 600. The rest use the odd-prime square tail. -/
open scoped BigOperators
namespace Goldbach.MidpointSift.Rung10Extended

open ArithmeticSupports SelbergCounting LogGridDP
open SourcePower.Rung10 SourcePower.Rung10.Budget
noncomputable section

private def smallSquarePrimes : Finset ℕ :=
  (Finset.Ico 53 600).filter Nat.Prime

private theorem small_square_card : smallSquarePrimes.card = 94 := by decide +kernel

private theorem small_square_sum : (∑ q ∈ smallSquarePrimes, 1/(q : ℝ)^2) ≤ 3651/10^6 := by
  have h : (∑ q ∈ smallSquarePrimes, 1/(q : ℚ)^2) ≤ (3651/10^6 : ℚ) := by decide +kernel
  have hr : (((∑ q ∈ smallSquarePrimes, 1/(q : ℚ)^2) : ℚ) : ℝ) ≤
      ((3651/10^6 : ℚ) : ℝ) := Rat.cast_le.mpr h
  push_cast at hr
  exact hr

theorem square_budget_of_length_and_split (N L m s z card : ℕ) (hN : N < s^2)
    (hm : 0 < m) (hL : m ≤ L) {nearSum farSum : ℝ}
    (hcard : ((Finset.Ico 53 z).filter Nat.Prime).card ≤ card)
    (hnear_sum : (∑ q ∈ (Finset.Ico 53 z).filter Nat.Prime, 1/(q : ℝ)^2) ≤ nearSum)
    (hfar_sum : ∀ P : Finset ℕ, (∀ q ∈ P, z≤q ∧ q.Prime) →
      (∑ q ∈ P, 1/(q : ℝ)^2) ≤ farSum) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2*cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ 2*(nearSum+(card : ℝ)*(1594323/((m : ℝ)*(155003625/1013004019))))+
        2*(farSum+(s : ℝ)/(m : ℝ))/(155003625/1013004019) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  let Near := Q.filter (fun q => q<z)
  let Far := Q.filter (fun q => ¬q<z)
  let d : ℝ := 155003625/1013004019
  let D := (L : ℝ)*goldbachDensity N primes.toFinset
  let E : ℝ := 1594323/((m : ℝ)*d)
  let f (q : ℕ) := 2*cappedPrimePowerBound N primes.toFinset L q 2 1/D
  have hP (q : ℕ) (hq : q ∈ primes.toFinset) := (primes_valid q hq).2
  have hq (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 53 ≤ q := by
    have hs := squarePrimeWindow_subset N primes.toFinset (Finset.mem_filter.mp hq).1
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1,deletion_prime_ge_fifty_three hs⟩
  have hLD : (m : ℝ)*d ≤ D := mul_le_mul
    (by exact_mod_cast hL) (density_lower N) (by norm_num [d]) (by positivity)
  have hd : 0 < d := by norm_num [d]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hDpos : 0 < D := (mul_pos hmR hd).trans_le hLD
  have hE : 0 ≤ E := div_nonneg (by norm_num) (mul_nonneg hmR.le hd.le)
  have hDroot : (∏ p ∈ primes.toFinset, (1+(nu N p : ℝ)))/D ≤ E := by
    exact (div_le_div_of_nonneg_right (root_mass_upper N) hDpos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hmR hd) hLD)
  have hnearSub : Near ⊆ (Finset.Ico 53 z).filter Nat.Prime := fun p hp => by
    obtain ⟨hQ,h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(hq p hQ).2,h⟩,(hq p hQ).1⟩
  have hnearCard : Near.card ≤ card := (Finset.card_le_card hnearSub).trans hcard
  have hnearSum : (∑ q ∈ Near, 1/(q : ℝ)^2) ≤ nearSum :=
    (Finset.sum_le_sum_of_subset_of_nonneg hnearSub (fun _ _ _ => by positivity)).trans hnear_sum
  have hnear : (∑ q ∈ Near, f q) ≤ 2*((nearSum : ℝ)+(card : ℝ)*E) := by
    calc
      _ ≤ ∑ q ∈ Near, 2*(1/(q : ℝ)^2+E) := by
        apply Finset.sum_le_sum
        intro q hqN
        have hp := (hq q (Finset.mem_filter.mp hqN).1).1
        have h := capped_linear_normalized N L q 2 hP (by omega) hp.pos 1
        push_cast at h
        unfold f
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (h.trans (add_le_add_left hDroot _)) (by norm_num)
      _ = 2*((∑ q ∈ Near, 1/(q : ℝ)^2)+(Near.card : ℝ)*E) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add hnearSum (mul_le_mul_of_nonneg_right (by exact_mod_cast hnearCard) hE))
        (by norm_num)
  have hfarCard : Far.card ≤ s := by
    have hsub : Far ⊆ Finset.range s := fun q hf => by
      have ht := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
      have hsq := (Finset.mem_filter.mp ht).2
      exact Finset.mem_range.mpr (Nat.lt_of_not_ge (fun hn => by
        have hm := Nat.pow_le_pow_left hn 2
        exact (not_le_of_gt hN) (hm.trans hsq)))
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hfarSum := hfar_sum Far
    (fun q hp => ⟨Nat.le_of_not_gt (Finset.mem_filter.mp hp).2,
      (hq q (Finset.mem_filter.mp hp).1).1⟩)
  have hfarrate : (∑ q ∈ Far, f q) ≤ 2*(farSum+(s : ℝ)/(m : ℝ))/d := by
    have hlen : (1 : ℝ)/L ≤ 1/(m : ℝ) :=
      one_div_le_one_div_of_le hmR (by exact_mod_cast hL)
    calc
      _ ≤ ∑ q ∈ Far, 2*(1/(q : ℝ)^2+1/(m : ℝ))/d := by
        apply Finset.sum_le_sum
        intro q hp
        have hb := capped_bare_normalized N L q 2 hP (by omega) (hq q (Finset.mem_filter.mp hp).1).1.pos 1
        push_cast at hb
        have hb' := hb.trans (div_le_div_of_nonneg_left (by positivity) hd (density_lower N))
        unfold f
        rw [mul_div_assoc,mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hb'.trans (div_le_div_of_nonneg_right (add_le_add_left hlen _) hd.le)
      _ = 2*((∑ q ∈ Far, 1/(q : ℝ)^2)+(Far.card : ℝ)/(m : ℝ))/d := by
        rw [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hd.le
        exact mul_le_mul_of_nonneg_left (add_le_add hfarSum
          (div_le_div_of_nonneg_right (by exact_mod_cast hfarCard) hmR.le)) (by norm_num)
  rw [Finset.sum_div]
  change (∑ q ∈ Q, f q) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not Q (fun q => q<z) f]
  exact add_le_add hnear hfarrate

theorem square_budget_of_length_and_window (N L m s : ℕ) (hN : N < s^2)
    (hm : 0 < m) (hL : m ≤ L) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2*cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ 2*(3651/10^6+94*(1594323/((m : ℝ)*(155003625/1013004019))))+
        2*(Goldbach.PrimeWheel.squareBudget 599+(s : ℝ)/(m : ℝ))/(155003625/1013004019) := by
  apply square_budget_of_length_and_split N L m s 600 94 hN hm hL
    small_square_card.le small_square_sum
  intro P hP
  have h := Goldbach.PrimeWheel.finite_prime_tail (z := 600) (by norm_num) P hP
  simpa only [show ((600 : ℕ) : ℝ)-1=599 by norm_num] using h

theorem square_budget_of_length_and_window_1050 (N L m s : ℕ) (hN : N < s^2)
    (hm : 0<m) (hL : m≤L) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2*cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      2*(3758048/10^9+161*(1594323/((m : ℝ)*(155003625/1013004019))))+
        2*(82459/10^9+Goldbach.PrimeWheel.squareBudget 2999+
          (s : ℝ)/(m : ℝ))/(155003625/1013004019) := by
  simpa only [add_assoc] using square_budget_of_length_and_split N L m s 1050 161 hN hm hL
    Goldbach.PrimeWheel.midpoint_square_prime_count_near
    Goldbach.PrimeWheel.midpoint_square_prime_sum_near
    Goldbach.PrimeWheel.midpoint_square_prime_sum_far

theorem square_budget_through_21e12 (N L : ℕ) (hN : N ≤ 21000000000000)
    (hL : 220000000000 ≤ L) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2*cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (28/1000 : ℝ) :=
  (square_budget_of_length_and_window N L 220000000000 5000000
    (by omega) (by decide) hL).trans (by norm_num [Goldbach.PrimeWheel.squareBudget])

theorem square_budget_through_26e12 (N L : ℕ) (hN : N ≤ 26000000000000)
    (hL : 300000000000 ≤ L) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2*cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (25/1000 : ℝ) :=
  (square_budget_of_length_and_window N L 300000000000 5100000
    (by omega) (by decide) hL).trans (by norm_num [Goldbach.PrimeWheel.squareBudget])

end
end Goldbach.MidpointSift.Rung10Extended
