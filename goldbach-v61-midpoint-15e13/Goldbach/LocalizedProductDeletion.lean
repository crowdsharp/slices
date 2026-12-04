import Goldbach.CommonPrimeWindow

/-! No double charge at primes dividing N; every cost also has the bare cap. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def localizedProductBudget (N c : ℕ) (P : Finset ℕ) (L : ℕ) (Ws Wc : ℕ → ℝ) : ℝ :=
  (∑ q ∈ (squarePrimeWindow N P).filter (fun q => ¬q ∣ N),
    2*cappedPrimePowerBound N P L q 2 (Ws q))+
  ∑ q ∈ commonPrimeWindow N c P,
    cappedPrimePowerBound N P L q 1 (Wc q)

theorem localized_product_penalty_sum_bound (N c d r L : ℕ) (hc1 : 1 ≤ c)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (Ws Wc : ℕ → ℝ)
    (hWs : ∀ q ∈ squarePrimeWindow N P, 1 ≤ Ws q)
    (hWc : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wc q)
    (hcQ : ∀ q ∈ deletionPrimeWindow N P, c.Coprime q)
    (hdQ : ∀ q ∈ deletionPrimeWindow N P, d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N)
    (ha : ∀ t < L, 0 < d*t+r) (hb : ∀ t < L, 0 < N-c*(d*t+r)) :
    (∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      productSquarePenalty (deletionPrimeWindow N P) (d*t+r) (N-c*(d*t+r))) ≤
      localizedProductBudget N c P L Ws Wc := by
  let Q := deletionPrimeWindow N P
  let Qs := (squarePrimeWindow N P).filter (fun q => ¬q ∣ N)
  let S := survivorSet (Finset.range L) P (productBad N c d r)
  have htL {t : ℕ} (ht : t ∈ S) : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hsub {q : ℕ} (hq : q ∈ Qs) : q ∈ Q :=
    squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1
  have hs : (∑ t ∈ S, squarePenalty Qs (d*t+r) (N-c*(d*t+r))) ≤
      ∑ q ∈ Qs, 2*cappedPrimePowerBound N P L q 2 (Ws q) := by
    simpa only [squarePenalty,one_mul] using
      (weighted_deletion_bound (Finset.range L) P Qs (productBad N c d r)
        (fun q t => q^2 ∣ d*t+r ∨ q^2 ∣ N-c*(d*t+r)) (fun _ => 1)
        (fun q => 2*cappedPrimePowerBound N P L q 2 (Ws q)) (fun _ _ => zero_le_one)
        (fun q hq => by
          have hQ := mem_deletionPrimeWindow.mp (hsub hq)
          have hn : ¬q^2 ∣ N := fun h => (Finset.mem_filter.mp hq).2
            ((dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans h)
          simpa only [if_neg hn] using pair_prime_power_capped_bound (k:=2) N c d r L hP
            (hWs q (Finset.mem_filter.mp hq).1) hQ.2.1 (by decide) hQ.2.2.2
            (hcQ q (hsub hq)) (hdQ q (hsub hq)) hcP hdP hwindow))
  have hc : (∑ t ∈ S, commonPenalty Q (d*t+r) (N-c*(d*t+r))) ≤
      ∑ q ∈ commonPrimeWindow N c P, cappedPrimePowerBound N P L q 1 (Wc q) := by
    have he : (∑ t ∈ S, commonPenalty Q (d*t+r) (N-c*(d*t+r))) =
        ∑ t ∈ S, ∑ q ∈ commonPrimeWindow N c P, if q ∣ d*t+r then (1 : ℝ) else 0 := by
      exact Finset.sum_congr rfl (fun t ht => commonPenalty_eq_commonWindow_left N c (d*t+r) P (hwindow t (htL ht))
        (ha t (htL ht)) (hb t (htL ht)))
    rw [he]
    simpa only [one_mul] using
      (weighted_deletion_bound (Finset.range L) P (commonPrimeWindow N c P) (productBad N c d r)
        (fun q t => q ∣ d*t+r) (fun _ => 1)
        (fun q => cappedPrimePowerBound N P L q 1 (Wc q)) (fun _ _ => zero_le_one)
        (fun q hq => by
          have hqQ := (Finset.mem_filter.mp hq).1
          have hQ := mem_deletionPrimeWindow.mp hqQ
          simpa only [pow_one] using left_prime_power_capped_bound (k:=1) N c d r L hP
            (hWc q hqQ) hQ.2.1 (by decide) hQ.2.2.2 (hcQ q hqQ) (hdQ q hqQ) hcP hdP hwindow))
  have he : (∑ t ∈ S, productSquarePenalty Q (d*t+r) (N-c*(d*t+r))) =
      (∑ t ∈ S, squarePenalty Qs (d*t+r) (N-c*(d*t+r)))+
      ∑ t ∈ S, commonPenalty Q (d*t+r) (N-c*(d*t+r)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    exact productSquarePenalty_canonical N c (d*t+r) (N-c*(d*t+r)) P rfl hcQ
      (hwindow t (htL ht)) (ha t (htL ht)) (hb t (htL ht))
      ((Nat.le_mul_of_pos_left _ hc1).trans (hwindow t (htL ht))) (Nat.sub_le _ _)
  exact he.trans_le (add_le_add hs hc)

theorem localizedProductBudget_le_previous (N c L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (Ws Wc : ℕ → ℝ)
    (hWc : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wc q) :
    localizedProductBudget N c P L Ws Wc ≤ orderedProductBudget N P L Ws Wc := by
  unfold localizedProductBudget orderedProductBudget
  apply add_le_add_left
  apply Finset.sum_le_sum_of_subset_of_nonneg (commonPrimeWindow_subset_divisors N c P)
  intro q hq _
  exact cappedPrimePowerBound_nonneg N L q 1 hP (hWc q (Finset.mem_filter.mp hq).1)

theorem localizedProductBudget_le_bare_sums (N c L : ℕ) (P : Finset ℕ) (Ws Wc : ℕ → ℝ) :
    localizedProductBudget N c P L Ws Wc ≤
      (∑ q ∈ (squarePrimeWindow N P).filter (fun q => ¬q ∣ N), 2*((L : ℝ)/(q^2 : ℕ)+1))+
      ∑ q ∈ commonPrimeWindow N c P, ((L : ℝ)/q+1) := by
  apply add_le_add
  · exact Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  · apply Finset.sum_le_sum
    intro q hq
    unfold cappedPrimePowerBound
    simp only [pow_one]
    exact min_le_right _ _

theorem localizedProductBudget_of_prime {N c : ℕ} (hN : N.Prime) (hc : 1 ≤ c)
    (P : Finset ℕ) (L : ℕ) (Ws Wc : ℕ → ℝ) :
    localizedProductBudget N c P L Ws Wc =
      ∑ q ∈ (squarePrimeWindow N P).filter (fun q => ¬q ∣ N),
        2*cappedPrimePowerBound N P L q 2 (Ws q) := by
  simp [localizedProductBudget,commonPrimeWindow_eq_empty_of_prime hN hc P]

end SelbergCounting
end Goldbach
