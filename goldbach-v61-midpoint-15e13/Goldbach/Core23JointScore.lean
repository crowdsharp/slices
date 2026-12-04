import Goldbach.Core23Count

/-! Scores and witness extraction for the enlarged core. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
open ArithmeticSupports SelbergCounting

def richertScore (M c r L : ℕ) (A K : ℝ) : ℝ :=
  ∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
    (1-(richert A (6*t+r)+richert A (M-c*(6*t+r)))/K)

theorem richertScore_eq (M c r L : ℕ) (A K : ℝ) :
    richertScore M c r L A K =
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad M c 6 r) : ℝ)-
      (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
        (richert A (6*t+r)+richert A (M-c*(6*t+r))))/K := by
  rw [richertScore,Finset.sum_sub_distrib,← Finset.sum_div]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,survivorSet_card]

def deletedRichertScore (N c r L : ℕ) (A K : ℝ) : ℝ :=
  richertScore N c r L A K-
    ∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N c 6 r),
      productSquarePenalty (deletionPrimeWindow N primes.toFinset) (6*t+r) (N-c*(6*t+r))

theorem deleted_score_le_clean_count (N c r L R ra rb : ℕ) (hc : 1 ≤ c)
    {A K : ℝ} (hK : 0 < K)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6)
    (htot : ∀ t < L, K ≤ ((R : ℝ)+1)-(Real.log (6*t+r : ℕ)+Real.log (N-c*(6*t+r) : ℕ))/A)
    (hleft : ∀ t < L, K ≤ ((ra : ℝ)+1)-Real.log (6*t+r : ℕ)/A)
    (hright : ∀ t < L, K ≤ ((rb : ℝ)+1)-Real.log (N-c*(6*t+r) : ℕ)/A) :
    deletedRichertScore N c r L A K ≤ (cleanJointCount N c 6 r L primes.toFinset R ra rb : ℝ) := by
  classical
  let P := primes.toFinset
  let Q := deletionPrimeWindow N P
  let S := survivorSet (Finset.range L) P (productBad N c 6 r)
  have htL {t : ℕ} (ht : t ∈ S) : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have haN (t : ℕ) (ht : t < L) : 6*t+r ≤ N := by
    exact (Nat.le_mul_of_pos_left _ hc).trans (hw t ht)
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
  have hcount := product_deleted_joint_weighted_count S (fun t => 6*t+r) (fun t => N-c*(6*t+r))
    Q R ra rb A K hK hcover
    (fun t ht => htot t (htL ht)) (fun t ht => hleft t (htL ht)) (fun t ht => hright t (htL ht))
  simpa only [deletedRichertScore,richertScore,Finset.sum_sub_distrib,cleanJointCount] using hcount

end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
