import Goldbach.Rung0LogCaps
import Goldbach.ImprovedJointSieve

/-! The actual deleted score bounds the number of simultaneous squarefree
almost-prime witnesses. No numerical budget is substituted at this step. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting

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

theorem explicit_deleted_score_le_count (N c r L : ℕ) (hc : 1 ≤ c) (hmax : N ≤ 3240000)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    deletedRichertScore N c r L (Real.log 1600) (19/10) ≤
      (cleanJointCount N c 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hcaps (t : ℕ) (ht : t < L) := component_joint_log_caps hmax (ha t ht) (hb t ht)
    ((Nat.le_mul_of_pos_left _ hc).trans (hw t ht)) (Nat.sub_le _ _)
  exact deleted_score_le_clean_count N c r L 5 3 3 hc (by norm_num) hw ha hb hcop
    (fun t ht => (hcaps t ht).1) (fun t ht => (hcaps t ht).2.1) (fun t ht => (hcaps t ht).2.2)

end Rung0
end LogGridDP
end Goldbach
