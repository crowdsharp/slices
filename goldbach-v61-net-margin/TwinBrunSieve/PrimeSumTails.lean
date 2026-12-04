import TwinBrunSieve.NaturalLogTails

namespace TwinBrunSieve
open scoped BigOperators

/-- Primes included in the finite part; the omitted tail begins strictly after N. -/
def primeCutoff (N : ℕ) : Finset Nat.Primes := (Finset.range (N+1)).subtype Nat.Prime

theorem mem_primeCutoff (N : ℕ) (p : Nat.Primes) :
    p ∈ primeCutoff N ↔ (p : ℕ) ≤ N := by
  change (p : {p : ℕ // Nat.Prime p}) ∈ (Finset.range (N+1)).subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype,Finset.mem_range]
  omega

/-- Injection into all integers makes the tail certificate independent of prime density. -/
theorem primeTail_abs_le_logTail {f : ℕ → ℝ} {C : ℝ} {k N : ℕ}
    (hC : 0 ≤ C) (hs : Summable (fun n : ℕ => |f n|))
    (hb : ∀ n : ℕ, |f n| ≤ C*logTailWeight k (n : ℝ)) :
    |∑' p : {p : Nat.Primes // p ∉ primeCutoff N}, f (p.val : ℕ)| ≤
      C*(∑' n : ℕ, logTailAfter k N n) := by
  have ht : Summable (fun p : {p : Nat.Primes // p ∉ primeCutoff N} => |f (p.val : ℕ)|) :=
    (hs.subtype Nat.Prime).subtype _
  have hg := (logTailAfter_summable k N).mul_left C
  have he : Function.Injective
      (fun p : {p : Nat.Primes // p ∉ primeCutoff N} => (p.val : ℕ)) := by
    intro p q h
    apply Subtype.ext
    exact Subtype.ext h
  calc
    _ ≤ ∑' p : {p : Nat.Primes // p ∉ primeCutoff N}, |f (p.val : ℕ)| := by
      have hn : Summable (fun p : {p : Nat.Primes // p ∉ primeCutoff N} =>
          ‖f (p.val : ℕ)‖) := by simpa only [Real.norm_eq_abs] using ht
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, C*logTailAfter k N n := by
      apply Summable.tsum_le_tsum_of_inj _ he _ _ ht hg
      · intro n hn
        exact mul_nonneg hC (logTailAfter_nonneg k N n)
      · intro p
        have hp : N < (p.val : ℕ) := by
          have h := p.property
          rw [mem_primeCutoff] at h
          omega
        simpa only [logTailAfter,if_pos hp] using hb (p.val : ℕ)
    _ = _ := tsum_mul_left

noncomputable def manuscriptS1Partial (N : ℕ) : ℝ :=
  2*Real.log 2+Real.log 3+∑ p ∈ primeCutoff N, largePrimeSlopeTerm p
noncomputable def manuscriptS2Partial (N : ℕ) : ℝ :=
  -4*(Real.log 2)^2-(3/2)*(Real.log 3)^2+
    ∑ p ∈ primeCutoff N, largePrimeCurvatureTerm p

theorem manuscriptS1_sub_partial (N : ℕ) :
    manuscriptS1-manuscriptS1Partial N =
      ∑' p : {p : Nat.Primes // p ∉ primeCutoff N}, largePrimeSlopeTerm p.val := by
  have h := primeSlopeSeries_summable.sum_add_tsum_subtype_compl (primeCutoff N)
  unfold manuscriptS1 manuscriptS1Partial
  linarith

theorem manuscriptS2_sub_partial (N : ℕ) :
    manuscriptS2-manuscriptS2Partial N =
      ∑' p : {p : Nat.Primes // p ∉ primeCutoff N}, largePrimeCurvatureTerm p.val := by
  have h := primeCurvatureSeries_summable.sum_add_tsum_subtype_compl (primeCutoff N)
  unfold manuscriptS2 manuscriptS2Partial
  linarith

theorem largePrimeSlopeTerm_nonneg (n : ℕ) : 0 ≤ largePrimeSlopeTerm n := by
  unfold largePrimeSlopeTerm
  split_ifs with hn
  · have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0 : ℝ) ≤ (n : ℝ)-1 := by linarith
    have hl := Real.log_natCast_nonneg n
    positivity
  · exact le_rfl

theorem largePrimeCurvatureTerm_nonpos (n : ℕ) : largePrimeCurvatureTerm n ≤ 0 := by
  unfold largePrimeCurvatureTerm
  split_ifs with hn
  · have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 ≤ 4*(n : ℝ)^2-5*(n : ℝ)+2 := by nlinarith
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp) (sq_nonneg _)
    · positivity
  · exact le_rfl

theorem manuscriptS1Partial_le (N : ℕ) : manuscriptS1Partial N ≤ manuscriptS1 := by
  apply sub_nonneg.mp
  rw [manuscriptS1_sub_partial]
  exact tsum_nonneg (fun p => largePrimeSlopeTerm_nonneg p.val)

theorem manuscriptS2_le_partial (N : ℕ) : manuscriptS2 ≤ manuscriptS2Partial N := by
  apply sub_nonpos.mp
  rw [manuscriptS2_sub_partial]
  exact tsum_nonpos (fun p => largePrimeCurvatureTerm_nonpos p.val)

theorem manuscriptS1_tail_bound {N : ℕ} (hN : 0 < N) (hlog : 1 ≤ Real.log (N : ℝ)) :
    |manuscriptS1-manuscriptS1Partial N| ≤ 4*logTailPrimitive1 (N : ℝ) := by
  rw [manuscriptS1_sub_partial]
  calc
    _ ≤ 4*(∑' n : ℕ, logTailAfter 1 N n) :=
      primeTail_abs_le_logTail (by norm_num) largePrimeSlopeTerm_abs_summable (fun n => by
        simpa only [logTailWeight,pow_one,abs_of_nonneg (Real.log_natCast_nonneg n)] using
          largePrimeSlopeTerm_bound n)
    _ ≤ _ := mul_le_mul_of_nonneg_left (logTailAfter_one_bound hN hlog) (by norm_num)

theorem manuscriptS2_tail_bound {N : ℕ} (hN : 0 < N) (hlog : 1 ≤ Real.log (N : ℝ)) :
    |manuscriptS2-manuscriptS2Partial N| ≤ 32*logTailPrimitive2 (N : ℝ) := by
  rw [manuscriptS2_sub_partial]
  calc
    _ ≤ 32*(∑' n : ℕ, logTailAfter 2 N n) :=
      primeTail_abs_le_logTail (by norm_num) largePrimeCurvatureTerm_abs_summable (fun n => by
        simpa only [logTailWeight,abs_of_nonneg (Real.log_natCast_nonneg n)] using
          largePrimeCurvatureTerm_bound n)
    _ ≤ _ := mul_le_mul_of_nonneg_left (logTailAfter_two_bound hN hlog) (by norm_num)

/-- A finite prime sum and an explicit tail give a one-sided enclosure of S1. -/
theorem manuscriptS1_enclosure {N : ℕ} (hN : 0 < N) (hlog : 1 ≤ Real.log (N : ℝ)) :
    manuscriptS1Partial N ≤ manuscriptS1 ∧
      manuscriptS1 ≤ manuscriptS1Partial N+4*(Real.log (N : ℝ)+1)/(N : ℝ) := by
  refine ⟨manuscriptS1Partial_le N,?_⟩
  have h := (abs_le.mp (manuscriptS1_tail_bound hN hlog)).2
  unfold logTailPrimitive1 at h
  rw [← mul_div_assoc] at h
  linarith

/-- S2 has negative omitted terms, so the finite sum is the upper endpoint. -/
theorem manuscriptS2_enclosure {N : ℕ} (hN : 0 < N) (hlog : 1 ≤ Real.log (N : ℝ)) :
    manuscriptS2Partial N-32*((Real.log (N : ℝ))^2+2*Real.log (N : ℝ)+2)/(N : ℝ)
      ≤ manuscriptS2 ∧ manuscriptS2 ≤ manuscriptS2Partial N := by
  refine ⟨?_,manuscriptS2_le_partial N⟩
  have h := (abs_le.mp (manuscriptS2_tail_bound hN hlog)).1
  unfold logTailPrimitive2 at h
  rw [← mul_div_assoc] at h
  linarith

end TwinBrunSieve
