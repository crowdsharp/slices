import Goldbach.Rung10JointCapData
import Goldbach.Rung10CoreCount

/-! The computed source cap, not a replacement constant, controls the actual
joint-count extraction. Positivity of the full eleventh-stage score is not asserted. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung10
open FixedPoint ArithmeticSupports SelbergCounting

def sourceK : ℝ := (jointCap.lo : ℝ)/(10^15 : ℝ)

theorem sourceK_positive : 0 < sourceK :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 39/20) jointCap_ge_thirty_nine_twentieths

theorem computed_component_caps {N a b : ℕ} (hmax : (N : ℝ) ≤ sourceTop)
    (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ N) :
    sourceK ≤ ((5 : ℕ)+1)-(Real.log (a : ℝ)+Real.log (b : ℝ))/sourceA ∧
    sourceK ≤ ((3 : ℕ)+1)-Real.log (a : ℝ)/sourceA ∧
    sourceK ≤ ((3 : ℕ)+1)-Real.log (b : ℝ)/sourceA := by
  have hk : sourceK ≤ min (4-Real.log sourceTop/sourceA) (6-2*Real.log (sourceTop/2)/sourceA) := by
    simpa only [sourceK,Int.cast_pow,Int.cast_ofNat] using
      (contains_bounds (by norm_num : (0 : ℤ) < 10^15) jointCap_sound).1
  have hk3 := hk.trans (min_le_left _ _)
  have hk5 := hk.trans (min_le_right _ _)
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hsum : (a : ℝ)+(b : ℝ) ≤ sourceTop :=
    (by exact_mod_cast hs : (a : ℝ)+(b : ℝ) ≤ N).trans hmax
  have hla := Real.log_le_log har (show (a : ℝ) ≤ sourceTop by linarith)
  have hlb := Real.log_le_log hbr (show (b : ℝ) ≤ sourceTop by linarith)
  have hp : (a : ℝ)*(b : ℝ) ≤ (sourceTop/2)^2 := by
    nlinarith [sq_nonneg ((a : ℝ)-(b : ℝ))]
  have hprod := Real.log_le_log (mul_pos har hbr) hp
  rw [Real.log_mul har.ne' hbr.ne',Real.log_pow] at hprod
  norm_num at hprod
  have hleft := div_le_div_of_nonneg_right hla sourceA_positive.le
  have hright := div_le_div_of_nonneg_right hlb sourceA_positive.le
  have htotal := div_le_div_of_nonneg_right hprod sourceA_positive.le
  norm_num
  exact ⟨by linarith,by linarith,by linarith⟩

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

theorem computed_deleted_score_le_count (N c r L : ℕ) (hc : 1 ≤ c) (hmax : (N : ℝ) ≤ sourceTop)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    deletedRichertScore N c r L sourceA sourceK ≤
      (cleanJointCount N c 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hsum (t : ℕ) (ht : t < L) : (6*t+r)+(N-c*(6*t+r)) ≤ N := by
    have hl := Nat.le_mul_of_pos_left (6*t+r) hc
    have hu := hw t ht
    omega
  have hcaps (t : ℕ) (ht : t < L) := computed_component_caps hmax (ha t ht) (hb t ht) (hsum t ht)
  exact deleted_score_le_clean_count N c r L 5 3 3 hc sourceK_positive hw ha hb hcop
    (fun t ht => (hcaps t ht).1) (fun t ht => (hcaps t ht).2.1) (fun t ht => (hcaps t ht).2.2)

end Rung10
end SourcePower
end Goldbach
