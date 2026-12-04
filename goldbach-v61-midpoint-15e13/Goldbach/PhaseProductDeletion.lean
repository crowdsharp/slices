import Goldbach.PhaseDeletionBounds

/-! Exact finite phases cap the localized product-square deletion budget. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def phaseProductBudget (N c d r : ℕ) (P : Finset ℕ) (L : ℕ) (Ws Wc : ℕ → ℝ) : ℝ :=
  (∑ q ∈ (squarePrimeWindow N P).filter (fun q => ¬q ∣ N),
    phasePairCost N c d r P L q 2 (Ws q))+
  ∑ q ∈ commonPrimeWindow N c P,
    phaseLeftCost N d r P L q 1 (Wc q)

theorem phase_product_penalty_sum_bound (N c d r L : ℕ) (hc1 : 1 ≤ c)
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
      phaseProductBudget N c d r P L Ws Wc := by
  let Q := deletionPrimeWindow N P
  let Qs := (squarePrimeWindow N P).filter (fun q => ¬q ∣ N)
  let S := survivorSet (Finset.range L) P (productBad N c d r)
  have htL {t : ℕ} (ht : t ∈ S) : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hsub {q : ℕ} (hq : q ∈ Qs) : q ∈ Q :=
    squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1
  have hs : (∑ t ∈ S, squarePenalty Qs (d*t+r) (N-c*(d*t+r))) ≤
      ∑ q ∈ Qs, phasePairCost N c d r P L q 2 (Ws q) := by
    simpa only [squarePenalty,one_mul] using
      (weighted_deletion_bound (Finset.range L) P Qs (productBad N c d r)
        (fun q t => q^2 ∣ d*t+r ∨ q^2 ∣ N-c*(d*t+r)) (fun _ => 1)
        (fun q => phasePairCost N c d r P L q 2 (Ws q)) (fun _ _ => zero_le_one)
        (fun q hq => by
          have hQ := mem_deletionPrimeWindow.mp (hsub hq)
          exact pair_prime_power_phase_bound (k:=2) N c d r L hP
            (hWs q (Finset.mem_filter.mp hq).1) hQ.2.1 (by decide) hQ.2.2.2
            (hcQ q (hsub hq)) (hdQ q (hsub hq)) hcP hdP hwindow))
  have hc : (∑ t ∈ S, commonPenalty Q (d*t+r) (N-c*(d*t+r))) ≤
      ∑ q ∈ commonPrimeWindow N c P, phaseLeftCost N d r P L q 1 (Wc q) := by
    have he : (∑ t ∈ S, commonPenalty Q (d*t+r) (N-c*(d*t+r))) =
        ∑ t ∈ S, ∑ q ∈ commonPrimeWindow N c P, if q ∣ d*t+r then (1 : ℝ) else 0 := by
      exact Finset.sum_congr rfl (fun t ht => commonPenalty_eq_commonWindow_left N c (d*t+r) P (hwindow t (htL ht))
        (ha t (htL ht)) (hb t (htL ht)))
    rw [he]
    simpa only [one_mul] using
      (weighted_deletion_bound (Finset.range L) P (commonPrimeWindow N c P) (productBad N c d r)
        (fun q t => q ∣ d*t+r) (fun _ => 1)
        (fun q => phaseLeftCost N d r P L q 1 (Wc q)) (fun _ _ => zero_le_one)
        (fun q hq => by
          have hqQ := (Finset.mem_filter.mp hq).1
          have hQ := mem_deletionPrimeWindow.mp hqQ
          simpa only [pow_one] using left_prime_power_phase_bound (k:=1) N c d r L hP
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

theorem phaseProductBudget_le_previous (N c d r L : ℕ) (P : Finset ℕ) (Ws Wc : ℕ → ℝ) :
    phaseProductBudget N c d r P L Ws Wc ≤ localizedProductBudget N c P L Ws Wc := by
  apply add_le_add
  · apply Finset.sum_le_sum
    intro q hq
    have hn : ¬q^2 ∣ N := fun h => (Finset.mem_filter.mp hq).2
      ((dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans h)
    simpa only [if_neg hn] using phasePairCost_le_previous N c d r P L q 2 (Ws q)
  · exact Finset.sum_le_sum (fun q _ => phaseLeftCost_le_previous N d r P L q 1 (Wc q))

end SelbergCounting
end Goldbach
