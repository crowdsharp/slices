import Goldbach.RankinBaselineCertified

/-! A reducible bounded bit-length calculation for ordinary kernel reduction
of the existing logarithm evaluator. The numerical evaluator is unchanged. -/
namespace Goldbach
namespace Logarithm
open FixedPoint

def smallSize (n : ℕ) : ℕ :=
  if n < 8 then 3 else if n < 16 then 4 else if n < 32 then 5 else
  if n < 64 then 6 else if n < 128 then 7 else if n < 256 then 8 else
  if n < 512 then 9 else if n < 1024 then 10 else if n < 2048 then 11 else
  if n < 4096 then 12 else if n < 8192 then 13 else if n < 16384 then 14 else 15

set_option maxHeartbeats 2000000 in
theorem smallSize_bounds {n : ℕ} (h5 : 5 ≤ n) (h20 : n ≤ 20000) :
    0 < smallSize n ∧ 2^(smallSize n-1) ≤ n ∧ n < 2^(smallSize n) := by
  have bands : ∃ k : ℕ, smallSize n = k ∧ 0 < k ∧ 2^(k-1) ≤ n ∧ n < 2^k := by
    by_cases h0 : n < 8
    · refine ⟨3, ?_, by norm_num, ?_, ?_⟩
      · simp only [smallSize,if_pos h0]
      all_goals norm_num; omega
    ·
      by_cases h1 : n < 16
      · refine ⟨4, ?_, by norm_num, ?_, ?_⟩
        · simp only [smallSize,if_neg h0,if_pos h1]
        all_goals norm_num; omega
      ·
        by_cases h2 : n < 32
        · refine ⟨5, ?_, by norm_num, ?_, ?_⟩
          · simp only [smallSize,if_neg h0,if_neg h1,if_pos h2]
          all_goals norm_num; omega
        ·
          by_cases h3 : n < 64
          · refine ⟨6, ?_, by norm_num, ?_, ?_⟩
            · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_pos h3]
            all_goals norm_num; omega
          ·
            by_cases h4 : n < 128
            · refine ⟨7, ?_, by norm_num, ?_, ?_⟩
              · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_pos h4]
              all_goals norm_num; omega
            ·
              by_cases h5 : n < 256
              · refine ⟨8, ?_, by norm_num, ?_, ?_⟩
                · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_pos h5]
                all_goals norm_num; omega
              ·
                by_cases h6 : n < 512
                · refine ⟨9, ?_, by norm_num, ?_, ?_⟩
                  · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_pos h6]
                  all_goals norm_num; omega
                ·
                  by_cases h7 : n < 1024
                  · refine ⟨10, ?_, by norm_num, ?_, ?_⟩
                    · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_pos h7]
                    all_goals norm_num; omega
                  ·
                    by_cases h8 : n < 2048
                    · refine ⟨11, ?_, by norm_num, ?_, ?_⟩
                      · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_pos h8]
                      all_goals norm_num; omega
                    ·
                      by_cases h9 : n < 4096
                      · refine ⟨12, ?_, by norm_num, ?_, ?_⟩
                        · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_pos h9]
                        all_goals norm_num; omega
                      ·
                        by_cases h10 : n < 8192
                        · refine ⟨13, ?_, by norm_num, ?_, ?_⟩
                          · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_pos h10]
                          all_goals norm_num; omega
                        ·
                          by_cases h11 : n < 16384
                          · refine ⟨14, ?_, by norm_num, ?_, ?_⟩
                            · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_pos h11]
                            all_goals norm_num; omega
                          ·
                            refine ⟨15, ?_, by norm_num, ?_, ?_⟩
                            · simp only [smallSize,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11]
                            all_goals norm_num; omega
  obtain ⟨k,hk,h⟩ := bands
  simpa only [hk] using h

theorem smallSize_eq {n : ℕ} (h5 : 5 ≤ n) (h20 : n ≤ 20000) : smallSize n = n.size := by
  have h := smallSize_bounds h5 h20
  have hl := Nat.lt_size.mpr h.2.1
  have hu := Nat.size_le.mpr h.2.2
  omega

def integerKernel (n : ℕ) : Interval :=
  let r := correctReduction ⟨n,2^(smallSize n-1),(smallSize n : ℤ)-1⟩
  rescaleDown (add (scaleInt logTwo r.shift) (atanhEval (10^24) r.num r.den)) (10^9)

theorem integerKernel_eq {n : ℕ} (h5 : 5 ≤ n) (h20 : n ≤ 20000) :
    integerKernel n = lnInteger n := by
  unfold integerKernel lnInteger lnRat lnRatHi reduceRatio
  rw [initialReduction_integer (by omega),smallSize_eq h5 h20]

def ratioKernel (n : ℕ) : Interval :=
  divCode (10^15) (integerKernel n) ⟨9903487552536128,9903487552536129⟩

theorem ratioKernel_eq {n : ℕ} (h5 : 5 ≤ n) (h20 : n ≤ 20000) :
    ratioKernel n = RankinSeries.Evaluation.primeRatio n := by
  rw [ratioKernel,integerKernel_eq h5 h20,← RankinSeries.Evaluation.log20k_eq]
  rfl

end Logarithm
end Goldbach
