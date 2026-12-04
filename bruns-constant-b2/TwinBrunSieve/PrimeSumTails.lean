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

end TwinBrunSieve
