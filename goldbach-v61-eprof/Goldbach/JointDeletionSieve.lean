import Goldbach.DeletionPrimeWindow

/-! A finite, arithmetic lower bound for clean candidates satisfying all caps.
No positivity of the explicit lower expression is assumed or asserted here. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports ProductCRT

def jointDeletionLower (N : ℕ) (P : Finset ℕ) (L : ℕ) (A K : ℝ)
    (Wr Ws Wc : ℕ → ℝ) : ℝ :=
  (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ)))-
    2*richertDeletionBudget N P (deletionPrimeWindow N P) L A Wr/K-
    squareDeletionBudget N P (squarePrimeWindow N P) L Ws-
    commonDeletionBudget N P (deletionPrimeWindow N P) L Wc

def cleanJointCount (N c d r L : ℕ) (P : Finset ℕ) (R ra rb : ℕ) : ℕ :=
  ((survivorSet (Finset.range L) P (productBad N c d r)).filter
    (fun t => cleanJoint (d*t+r) (N-c*(d*t+r)) R ra rb)).card

theorem joint_deletion_count_lower (N c r L R ra rb : ℕ) (hc : c=1 ∨ c=2)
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
    jointDeletionLower N P L A K Wr Ws Wc ≤ (cleanJointCount N c 6 r L P R ra rb : ℝ) := by
  let Q := deletionPrimeWindow N P
  let Qs := squarePrimeWindow N P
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
  have hsub : Qs ⊆ Q := squarePrimeWindow_subset N P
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
  have hscov : ∀ t ∈ S, ∀ q, q.Prime → (q^2 ∣ 6*t+r ∨ q^2 ∣ N-c*(6*t+r)) → q ∈ Qs := by
    intro t ht q hp hd
    rcases hd with hd | hd
    · exact Finset.mem_filter.mpr ⟨hqa ht hp ((dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hd),
        (Nat.le_of_dvd (ha t (htL ht)) hd).trans (haN t (htL ht))⟩
    · exact Finset.mem_filter.mpr ⟨hqb ht hp ((dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hd),
        (Nat.le_of_dvd (hb t (htL ht)) hd).trans (Nat.sub_le _ _)⟩
  have hbase := goldbach_richert_score_lower N c 6 r L hP (fun q hq => (hQ q hq).1)
    hQP Wr hWr hcQ hdQ hcP hdP hwindow hA hK
    (fun t ht => (ha t (htL ht)).ne') (fun t ht => (hb t (htL ht)).ne')
    (fun t ht q hq _ => Finset.mem_union_right _ (hqa ht (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)))
    (fun t ht q hq _ => Finset.mem_union_right _ (hqb ht (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)))
  have hsq := square_penalty_sum_bound N c 6 r L hP
    (fun q hq => (hQ q (hsub hq)).1)
    (Finset.disjoint_left.mpr (fun q hq hp => Finset.disjoint_left.mp hQP (hsub hq) hp))
    Ws hWs (fun q hq => hcQ q (hsub hq)) (fun q hq => hdQ q (hsub hq)) hcP hdP hwindow
  have hcm := common_penalty_sum_bound N c 6 r L hP (fun q hq => (hQ q hq).1)
    hQP Wc hWc hcQ hdQ hcP hdP hwindow
  have hcount := deleted_joint_weighted_count S (fun t => 6*t+r) (fun t => N-c*(6*t+r))
    Qs Q R ra rb A K hK hscov (fun t ht q hp hd _ => hqa ht hp hd)
    (fun t ht => htot t (htL ht)) (fun t ht => hleft t (htL ht)) (fun t ht => hright t (htL ht))
  simp only [Finset.sum_sub_distrib] at hcount hbase
  change jointDeletionLower N P L A K Wr Ws Wc ≤ _
  unfold jointDeletionLower
  exact (sub_le_sub (sub_le_sub hbase hsq) hcm).trans hcount

theorem exists_cleanJoint_of_positive_lower (N c d r L R ra rb : ℕ) (P : Finset ℕ)
    {B : ℝ} (hbound : B ≤ (cleanJointCount N c d r L P R ra rb : ℝ)) (hpos : 0 < B) :
    ∃ t < L, (∀ p ∈ P, ¬ productBad N c d r p t) ∧
      cleanJoint (d*t+r) (N-c*(d*t+r)) R ra rb := by
  have hcard : 0 < cleanJointCount N c d r L P R ra rb := by
    exact_mod_cast (lt_of_lt_of_le hpos hbound)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hcard
  obtain ⟨hs,hclean⟩ := Finset.mem_filter.mp ht
  obtain ⟨hL,havoid⟩ := Finset.mem_filter.mp hs
  exact ⟨t,Finset.mem_range.mp hL,havoid,hclean⟩

end SelbergCounting
end Goldbach
