import Goldbach.CappedRichertPenalty

/-! Stronger finite joint count: exact product-square charges and capped costs. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports ProductCRT

def improvedJointLower (N : ℕ) (P : Finset ℕ) (L : ℕ) (A K : ℝ)
    (Wr Ws Wc : ℕ → ℝ) : ℝ :=
  (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ)))-
    2*cappedRichertBudget N P (deletionPrimeWindow N P) L A Wr/K-
    orderedProductBudget N P L Ws Wc

theorem product_deleted_joint_weighted_count {ι : Type*} (S : Finset ι) (a b : ι → ℕ)
    (Q : Finset ℕ) (R ra rb : ℕ) (A K : ℝ) (hK : 0 < K)
    (hcover : ∀ i ∈ S, ∀ q, q.Prime → q^2 ∣ a i*b i → q ∈ Q)
    (ht : ∀ i ∈ S, K ≤ ((R : ℝ)+1)-(Real.log (a i)+Real.log (b i))/A)
    (hl : ∀ i ∈ S, K ≤ ((ra : ℝ)+1)-Real.log (a i)/A)
    (hr : ∀ i ∈ S, K ≤ ((rb : ℝ)+1)-Real.log (b i)/A) :
    (∑ i ∈ S, (1-(richert A (a i)+richert A (b i))/K-productSquarePenalty Q (a i) (b i))) ≤
      ((S.filter (fun i => cleanJoint (a i) (b i) R ra rb)).card : ℝ) := by
  apply weighted_count_bound
  · intro i hi
    have hn := div_nonneg (add_nonneg (richert_nonneg A (a i)) (richert_nonneg A (b i))) hK.le
    have hp := productSquarePenalty_nonneg Q (a i) (b i)
    linarith
  · intro i hi hnot
    by_contra hn
    have hs : 0 < 1-(richert A (a i)+richert A (b i))/K-productSquarePenalty Q (a i) (b i) := lt_of_not_ge hn
    have hp := productSquarePenalty_nonneg Q (a i) (b i)
    have hnon := div_nonneg (add_nonneg (richert_nonneg A (a i)) (richert_nonneg A (b i))) hK.le
    have hsq := squarefree_of_productSquarePenalty_lt_one Q (a i) (b i) (hcover i hi) (by linarith)
    exact hnot ⟨hsq,joint_score_caps hsq.of_mul_left hsq.of_mul_right A K hK
      (ht i hi) (hl i hi) (hr i hi) (by linarith)⟩

theorem improved_joint_count_lower (N c r L R ra rb : ℕ) (hc : c=1 ∨ c=2)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr Ws Wc : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (hWs : ∀ q ∈ squarePrimeWindow N P, 1 ≤ Ws q)
    (hWc : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wc q)
    (hwindow : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6)
    (htot : ∀ t < L, K ≤ ((R : ℝ)+1)-(Real.log (6*t+r : ℕ)+Real.log (N-c*(6*t+r) : ℕ))/A)
    (hleft : ∀ t < L, K ≤ ((ra : ℝ)+1)-Real.log (6*t+r : ℕ)/A)
    (hright : ∀ t < L, K ≤ ((rb : ℝ)+1)-Real.log (N-c*(6*t+r) : ℕ)/A) :
    improvedJointLower N P L A K Wr Ws Wc ≤ (cleanJointCount N c 6 r L P R ra rb : ℝ) := by
  let Q := deletionPrimeWindow N P
  let S := survivorSet (Finset.range L) P (productBad N c 6 r)
  have hQ : ∀ q ∈ Q, q.Prime ∧ 5 ≤ q := fun q hq =>
    ⟨(mem_deletionPrimeWindow.mp hq).2.1,(mem_deletionPrimeWindow.mp hq).2.2.1⟩
  have hQP : Disjoint Q P := deletionPrimeWindow_disjoint N P
  have hcprime {q : ℕ} (hp : q.Prime) (h5 : 5 ≤ q) : c.Coprime q := by
    rcases hc with rfl | rfl
    · exact Nat.coprime_one_left q
    · exact two_coprime_prime_of_ge_five hp h5
  have hcP : ∀ p ∈ P, c.Coprime p := fun p hp => hcprime (hP p hp).1 (hP p hp).2
  have hdP : ∀ p ∈ P, Nat.Coprime 6 p := fun p hp => six_coprime_prime (hP p hp).1 (hP p hp).2
  have hcQ : ∀ q ∈ Q, c.Coprime q := fun q hq => hcprime (hQ q hq).1 (hQ q hq).2
  have hdQ : ∀ q ∈ Q, Nat.Coprime 6 q := fun q hq => six_coprime_prime (hQ q hq).1 (hQ q hq).2
  have htL {t : ℕ} (ht : t ∈ S) : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have haN (t : ℕ) (ht : t < L) : 6*t+r ≤ N := by
    have hc1 : 1 ≤ c := by rcases hc with rfl | rfl <;> omega
    exact (Nat.le_mul_of_pos_left _ hc1).trans (hwindow t ht)
  have hqa {t q : ℕ} (ht : t ∈ S) (hp : q.Prime) (hd : q ∣ 6*t+r) : q ∈ Q := by
    apply prime_divisor_mem_deletionWindow P (ha t (htL ht)) (haN t (htL ht))
      (Nat.coprime_mul_iff_left.mp (hcop t (htL ht))).1 _ hp hd
    intro p hpP hpd
    exact (Finset.mem_filter.mp ht).2 p hpP (dvd_mul_of_dvd_left hpd _)
  have hqb {t q : ℕ} (ht : t ∈ S) (hp : q.Prime) (hd : q ∣ N-c*(6*t+r)) : q ∈ Q := by
    apply prime_divisor_mem_deletionWindow P (hb t (htL ht)) (Nat.sub_le _ _)
      (Nat.coprime_mul_iff_left.mp (hcop t (htL ht))).2 _ hp hd
    intro p hpP hpd
    exact (Finset.mem_filter.mp ht).2 p hpP (dvd_mul_of_dvd_right hpd _)
  have hcover : ∀ t ∈ S, ∀ q, q.Prime → q^2 ∣ (6*t+r)*(N-c*(6*t+r)) → q ∈ Q := by
    intro t ht q hp hd
    have hd' := (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hd
    rcases hp.dvd_mul.mp hd' with h | h
    · exact hqa ht hp h
    · exact hqb ht hp h
  have hbase := goldbach_capped_richert_score_lower N c 6 r L hP (fun q hq => (hQ q hq).1)
    hQP Wr hWr hcQ hdQ hcP hdP hwindow hA hK
    (fun t ht => (ha t (htL ht)).ne') (fun t ht => (hb t (htL ht)).ne')
    (fun t ht q hq _ => Finset.mem_union_right _ (hqa ht (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)))
    (fun t ht q hq _ => Finset.mem_union_right _ (hqb ht (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)))
  have hprod := ordered_product_penalty_sum_bound N c 6 r L
    (by rcases hc with rfl | rfl <;> omega) hP Ws Wc hWs hWc hcQ hdQ hcP hdP hwindow ha hb
  have hcount := product_deleted_joint_weighted_count S (fun t => 6*t+r) (fun t => N-c*(6*t+r))
    Q R ra rb A K hK hcover
    (fun t ht => htot t (htL ht)) (fun t ht => hleft t (htL ht)) (fun t ht => hright t (htL ht))
  simp only [Finset.sum_sub_distrib] at hcount hbase
  unfold improvedJointLower
  exact (sub_le_sub hbase hprod).trans hcount

theorem improvedJointLower_ge_previous (N L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (A : ℝ) {K : ℝ} (hK : 0 < K)
    (Wr Ws Wc : ℕ → ℝ) (hWs : ∀ q ∈ squarePrimeWindow N P, 1 ≤ Ws q) :
    jointDeletionLower N P L A K Wr Ws Wc ≤ improvedJointLower N P L A K Wr Ws Wc := by
  have hr := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cappedRichertBudget_le_previous N P (deletionPrimeWindow N P) L A Wr)
      (by norm_num : (0 : ℝ) ≤ 2)) hK.le
  have hp := orderedProductBudget_le_previous N L hP Ws Wc hWs
  unfold jointDeletionLower improvedJointLower
  linarith

end SelbergCounting
end Goldbach
