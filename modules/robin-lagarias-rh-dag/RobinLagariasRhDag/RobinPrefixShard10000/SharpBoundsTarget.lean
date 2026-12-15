import RobinLagariasRhDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith.Frontend

open scoped Classical

namespace RobinLagariasRhDag.RobinPrefixShard10000

open RobinLagariasRhDag.Specs
open scoped BigOperators

private theorem exp_fraction_bound {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) {q : ℝ}
    (hq : 0 ≤ q) (h : (2719/1000 : ℝ)^a < q^b) : Real.exp (a/b : ℝ) < q := by
  have hBase : Real.exp 1 < (2719/1000 : ℝ) :=
    Real.exp_one_lt_d9.trans (by norm_num)
  have hPow : Real.exp 1 ^ a < q ^ b :=
    (pow_lt_pow_left₀ hBase (Real.exp_nonneg _) ha).trans h
  apply (pow_lt_pow_iff_left₀ (Real.exp_nonneg _) hq hb).mp
  rw [← Real.exp_nat_mul,show (b:ℝ)*(a/b : ℝ)=(a:ℝ)*1 by
    have hbc : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    rw [← mul_div_assoc,mul_comm (b:ℝ),mul_div_cancel_right₀ _ hbc,mul_one],
    Real.exp_nat_mul]
  exact hPow

private theorem exp_gamma_bound : (7/4 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
  have hH : (4278/1000 : ℝ) < (harmonic 40 : ℝ) := by
    norm_num [harmonic_succ,harmonic_zero]
  have hSeries := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 4278/1000 by norm_num) 17
  have hNu : (7/4 : ℝ)*41 < Real.exp (4278/1000 : ℝ) := by
    apply lt_of_lt_of_le _ hSeries
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  have hGamma := Real.exp_lt_exp.mpr (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 40)
  have hExp : Real.exp (harmonic 40 : ℝ) / 41 < Real.exp Real.eulerMascheroniConstant := by
    rw [Real.eulerMascheroniSeq,show ((40:ℕ):ℝ)+1=41 by norm_num,
      Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<41)] at hGamma
    exact hGamma
  apply lt_trans _ hExp
  exact (lt_div_iff₀ (by norm_num : (0:ℝ)<41)).mpr (hNu.trans (Real.exp_lt_exp.mpr hH))

private theorem loglog_basic {n : ℕ} (hn : 5040 < n) :
    (17/8 : ℝ) < Real.log (Real.log (n:ℝ)) := by
  have h1 : Real.exp (17/8 : ℝ) < (17/2 : ℝ) :=
    exp_fraction_bound (a:=17) (b:=8) (by decide) (by decide) (by norm_num) (by norm_num)
  have h2 : Real.exp (17/2 : ℝ) < (5041 : ℝ) :=
    exp_fraction_bound (a:=17) (b:=2) (by decide) (by decide) (by norm_num) (by norm_num)
  have hnPos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hnBound : (5041:ℝ) ≤ n := by exact_mod_cast (show 5041≤n by omega)
  have hLog := (Real.lt_log_iff_exp_lt hnPos).mpr (h2.trans_le hnBound)
  exact (Real.lt_log_iff_exp_lt (by linarith : 0 < Real.log (n:ℝ))).mpr (h1.trans hLog)

private theorem loglog_exception {n : ℕ} (hn : 7560 ≤ n) :
    (109/50 : ℝ) < Real.log (Real.log (n:ℝ)) := by
  have h1 : Real.exp (109/50 : ℝ) < (89/10 : ℝ) :=
    exp_fraction_bound (a:=109) (b:=50) (by decide) (by decide) (by norm_num) (by norm_num)
  have h2 : Real.exp (89/10 : ℝ) < (7560 : ℝ) :=
    exp_fraction_bound (a:=89) (b:=10) (by decide) (by decide) (by norm_num) (by norm_num)
  have hnPos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hnBound : (7560:ℝ) ≤ n := by exact_mod_cast hn
  have hLog := (Real.lt_log_iff_exp_lt hnPos).mpr (h2.trans_le hnBound)
  exact (Real.lt_log_iff_exp_lt (by linarith : 0 < Real.log (n:ℝ))).mpr (h1.trans hLog)

private def threshold (n : ℕ) : ℕ := if n=7560 ∨ n=9240 then 381 else 370

private theorem from_ratio {n : ℕ} (hn : 5040 < n)
    (h : 100 * n.divisors.sum id ≤ threshold n * n) : SatisfiesRobin n := by
  have hPos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hFactor : (threshold n:ℝ)/100 <
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n:ℝ)) := by
    unfold threshold
    split
    · rename_i hEx
      have hL := loglog_exception (show 7560≤n by omega)
      have hh := mul_lt_mul exp_gamma_bound hL.le (by linarith : (0:ℝ)<109/50)
        (Real.exp_nonneg _)
      norm_num at hh ⊢
      linarith
    · have hL := loglog_basic hn
      have hh := mul_lt_mul exp_gamma_bound hL.le (by linarith : (0:ℝ)<17/8)
        (Real.exp_nonneg _)
      norm_num at hh ⊢
      linarith
  have hC : (100:ℝ)*(n.divisors.sum id : ℕ) ≤ (threshold n:ℝ)*(n:ℝ) := by exact_mod_cast h
  have hL : ((n.divisors.sum id : ℕ) : ℝ) ≤ (threshold n:ℝ)/100*(n:ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    simpa [mul_comm] using hC
  exact hL.trans_lt (by
    have hM := mul_lt_mul_of_pos_right hFactor hPos
    simpa [mul_assoc,mul_left_comm,mul_comm] using hM)

private def contribution (n d : ℕ) : ℕ :=
  (if d ∣ n ∧ d ≤ n/d then d else 0) + (if d ∣ n ∧ d < n/d then n/d else 0)

private def pairSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => pairSum n d + contribution n d

private theorem pair_sum_range (n k : ℕ) :
    pairSum n k = ∑ d ∈ Finset.range k, contribution n d := by
  induction k with
  | zero => simp [pairSum]
  | succ k ih => rw [pairSum,Finset.sum_range_succ,ih]

private theorem quotient_dvd {n d : ℕ} (h : d ∣ n) : n/d ∣ n :=
  ⟨d,(Nat.div_mul_cancel h).symm⟩

private theorem quotient_involution {n d : ℕ} (hn : n ≠ 0) (h : d ∣ n) :
    n/(n/d)=d := by
  have he := Nat.div_mul_cancel h
  have hp : 0<n/d := by
    by_contra hz
    have hz' : n/d = 0 := Nat.eq_zero_of_not_pos hz
    rw [hz',zero_mul] at he
    exact hn he.symm
  calc
    n/(n/d) = (n/d*d)/(n/d) := congrArg (·/(n/d)) he.symm
    _ = d := Nat.mul_div_cancel_left _ hp

private theorem small_if_le_quotient {n d : ℕ} (hn : n ≤ 10000) (h : d ∣ n)
    (hle : d ≤ n/d) : d < 101 := by
  by_contra! hBig
  have hMul : 101*101 ≤ (n/d)*d := Nat.mul_le_mul (hBig.trans hle) hBig
  rw [Nat.div_mul_cancel h] at hMul
  omega

private theorem pair_sum_exact {n : ℕ} (hPos : 0 < n) (hn : n ≤ 10000) :
    pairSum n 101 = n.divisors.sum id := by
  classical
  let low := (Finset.range 101).filter (fun d => d ∣ n ∧ d ≤ n/d)
  let strict := (Finset.range 101).filter (fun d => d ∣ n ∧ d < n/d)
  have hInj : Set.InjOn (fun d : ℕ => n/d) (↑strict : Set ℕ) := by
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2.1
    have hb' := (Finset.mem_filter.mp hb).2.1
    have hc := congrArg (fun k : ℕ => n/k) he
    rwa [quotient_involution hPos.ne' ha',quotient_involution hPos.ne' hb'] at hc
  have hDisj : Disjoint low (strict.image (fun d => n/d)) := by
    apply Finset.disjoint_left.mpr
    intro x hLow hImage
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hImage
    obtain ⟨hA,hlt⟩ := (Finset.mem_filter.mp ha).2
    have hL := (Finset.mem_filter.mp hLow).2.2
    rw [quotient_involution hPos.ne' hA] at hL
    omega
  have hUnion : low ∪ strict.image (fun d => n/d) = n.divisors := by
    ext d
    rw [Finset.mem_union,Nat.mem_divisors]
    constructor
    · rintro (hLow|hImage)
      · exact ⟨(Finset.mem_filter.mp hLow).2.1,hPos.ne'⟩
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hImage
        exact ⟨quotient_dvd (Finset.mem_filter.mp ha).2.1,hPos.ne'⟩
    · intro ⟨hd,_⟩
      by_cases hle : d ≤ n/d
      · exact Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (small_if_le_quotient hn hd hle),hd,hle⟩)
      · have hlt : n/d < n/(n/d) := by
          rw [quotient_involution hPos.ne' hd]
          omega
        have hQ := quotient_dvd hd
        have hMem : n/d ∈ strict := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (small_if_le_quotient hn hQ hlt.le),hQ,hlt⟩
        exact Or.inr (Finset.mem_image.mpr ⟨n/d,hMem,quotient_involution hPos.ne' hd⟩)
  rw [pair_sum_range,← hUnion,Finset.sum_union hDisj,Finset.sum_image hInj]
  simp only [low,strict,Finset.sum_filter,id_eq]
  exact Finset.sum_add_distrib


private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len+1 => checkRange lo len && decide
      (100 * pairSum (lo+len) 101 ≤ threshold (lo+len) * (lo+len))

private theorem check_sound {lo len : ℕ} (h : checkRange lo len = true)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n < lo+len) :
    100 * pairSum n 101 ≤ threshold n * n := by
  induction len with
  | zero => omega
  | succ len ih =>
    have hh := Bool.and_eq_true_iff.mp h
    by_cases hlt : n < lo+len
    · exact ih hh.1 hlt
    · have he : n = lo+len := by omega
      exact he.symm ▸ of_decide_eq_true hh.2


private theorem shard_5041_5060 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5060) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5041 20 = true from rfl) hlo (by omega)

private theorem shard_5061_5079 (n : ℕ) (hlo : 5061 ≤ n) (hhi : n ≤ 5079) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5061 19 = true from rfl) hlo (by omega)

private theorem shard_5041_5079 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5079) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5060
  · exact shard_5041_5060 n hlo h
  · exact shard_5061_5079 n (by omega) hhi

private theorem shard_5080_5099 (n : ℕ) (hlo : 5080 ≤ n) (hhi : n ≤ 5099) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5080 20 = true from rfl) hlo (by omega)

private theorem shard_5100_5118 (n : ℕ) (hlo : 5100 ≤ n) (hhi : n ≤ 5118) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5100 19 = true from rfl) hlo (by omega)

private theorem shard_5080_5118 (n : ℕ) (hlo : 5080 ≤ n) (hhi : n ≤ 5118) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5099
  · exact shard_5080_5099 n hlo h
  · exact shard_5100_5118 n (by omega) hhi

private theorem shard_5041_5118 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5118) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5079
  · exact shard_5041_5079 n hlo h
  · exact shard_5080_5118 n (by omega) hhi

private theorem shard_5119_5138 (n : ℕ) (hlo : 5119 ≤ n) (hhi : n ≤ 5138) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5119 20 = true from rfl) hlo (by omega)

private theorem shard_5139_5157 (n : ℕ) (hlo : 5139 ≤ n) (hhi : n ≤ 5157) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5139 19 = true from rfl) hlo (by omega)

private theorem shard_5119_5157 (n : ℕ) (hlo : 5119 ≤ n) (hhi : n ≤ 5157) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5138
  · exact shard_5119_5138 n hlo h
  · exact shard_5139_5157 n (by omega) hhi

private theorem shard_5158_5176 (n : ℕ) (hlo : 5158 ≤ n) (hhi : n ≤ 5176) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5158 19 = true from rfl) hlo (by omega)

private theorem shard_5177_5195 (n : ℕ) (hlo : 5177 ≤ n) (hhi : n ≤ 5195) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5177 19 = true from rfl) hlo (by omega)

private theorem shard_5158_5195 (n : ℕ) (hlo : 5158 ≤ n) (hhi : n ≤ 5195) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5176
  · exact shard_5158_5176 n hlo h
  · exact shard_5177_5195 n (by omega) hhi

private theorem shard_5119_5195 (n : ℕ) (hlo : 5119 ≤ n) (hhi : n ≤ 5195) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5157
  · exact shard_5119_5157 n hlo h
  · exact shard_5158_5195 n (by omega) hhi

private theorem shard_5041_5195 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5195) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5118
  · exact shard_5041_5118 n hlo h
  · exact shard_5119_5195 n (by omega) hhi

private theorem shard_5196_5215 (n : ℕ) (hlo : 5196 ≤ n) (hhi : n ≤ 5215) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5196 20 = true from rfl) hlo (by omega)

private theorem shard_5216_5234 (n : ℕ) (hlo : 5216 ≤ n) (hhi : n ≤ 5234) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5216 19 = true from rfl) hlo (by omega)

private theorem shard_5196_5234 (n : ℕ) (hlo : 5196 ≤ n) (hhi : n ≤ 5234) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5215
  · exact shard_5196_5215 n hlo h
  · exact shard_5216_5234 n (by omega) hhi

private theorem shard_5235_5254 (n : ℕ) (hlo : 5235 ≤ n) (hhi : n ≤ 5254) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5235 20 = true from rfl) hlo (by omega)

private theorem shard_5255_5273 (n : ℕ) (hlo : 5255 ≤ n) (hhi : n ≤ 5273) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5255 19 = true from rfl) hlo (by omega)

private theorem shard_5235_5273 (n : ℕ) (hlo : 5235 ≤ n) (hhi : n ≤ 5273) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5254
  · exact shard_5235_5254 n hlo h
  · exact shard_5255_5273 n (by omega) hhi

private theorem shard_5196_5273 (n : ℕ) (hlo : 5196 ≤ n) (hhi : n ≤ 5273) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5234
  · exact shard_5196_5234 n hlo h
  · exact shard_5235_5273 n (by omega) hhi

private theorem shard_5274_5293 (n : ℕ) (hlo : 5274 ≤ n) (hhi : n ≤ 5293) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5274 20 = true from rfl) hlo (by omega)

private theorem shard_5294_5312 (n : ℕ) (hlo : 5294 ≤ n) (hhi : n ≤ 5312) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5294 19 = true from rfl) hlo (by omega)

private theorem shard_5274_5312 (n : ℕ) (hlo : 5274 ≤ n) (hhi : n ≤ 5312) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5293
  · exact shard_5274_5293 n hlo h
  · exact shard_5294_5312 n (by omega) hhi

private theorem shard_5313_5331 (n : ℕ) (hlo : 5313 ≤ n) (hhi : n ≤ 5331) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5313 19 = true from rfl) hlo (by omega)

private theorem shard_5332_5350 (n : ℕ) (hlo : 5332 ≤ n) (hhi : n ≤ 5350) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5332 19 = true from rfl) hlo (by omega)

private theorem shard_5313_5350 (n : ℕ) (hlo : 5313 ≤ n) (hhi : n ≤ 5350) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5331
  · exact shard_5313_5331 n hlo h
  · exact shard_5332_5350 n (by omega) hhi

private theorem shard_5274_5350 (n : ℕ) (hlo : 5274 ≤ n) (hhi : n ≤ 5350) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5312
  · exact shard_5274_5312 n hlo h
  · exact shard_5313_5350 n (by omega) hhi

private theorem shard_5196_5350 (n : ℕ) (hlo : 5196 ≤ n) (hhi : n ≤ 5350) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5273
  · exact shard_5196_5273 n hlo h
  · exact shard_5274_5350 n (by omega) hhi

private theorem shard_5041_5350 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5350) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5195
  · exact shard_5041_5195 n hlo h
  · exact shard_5196_5350 n (by omega) hhi

private theorem shard_5351_5370 (n : ℕ) (hlo : 5351 ≤ n) (hhi : n ≤ 5370) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5351 20 = true from rfl) hlo (by omega)

private theorem shard_5371_5389 (n : ℕ) (hlo : 5371 ≤ n) (hhi : n ≤ 5389) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5371 19 = true from rfl) hlo (by omega)

private theorem shard_5351_5389 (n : ℕ) (hlo : 5351 ≤ n) (hhi : n ≤ 5389) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5370
  · exact shard_5351_5370 n hlo h
  · exact shard_5371_5389 n (by omega) hhi

private theorem shard_5390_5409 (n : ℕ) (hlo : 5390 ≤ n) (hhi : n ≤ 5409) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5390 20 = true from rfl) hlo (by omega)

private theorem shard_5410_5428 (n : ℕ) (hlo : 5410 ≤ n) (hhi : n ≤ 5428) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5410 19 = true from rfl) hlo (by omega)

private theorem shard_5390_5428 (n : ℕ) (hlo : 5390 ≤ n) (hhi : n ≤ 5428) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5409
  · exact shard_5390_5409 n hlo h
  · exact shard_5410_5428 n (by omega) hhi

private theorem shard_5351_5428 (n : ℕ) (hlo : 5351 ≤ n) (hhi : n ≤ 5428) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5389
  · exact shard_5351_5389 n hlo h
  · exact shard_5390_5428 n (by omega) hhi

private theorem shard_5429_5448 (n : ℕ) (hlo : 5429 ≤ n) (hhi : n ≤ 5448) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5429 20 = true from rfl) hlo (by omega)

private theorem shard_5449_5467 (n : ℕ) (hlo : 5449 ≤ n) (hhi : n ≤ 5467) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5449 19 = true from rfl) hlo (by omega)

private theorem shard_5429_5467 (n : ℕ) (hlo : 5429 ≤ n) (hhi : n ≤ 5467) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5448
  · exact shard_5429_5448 n hlo h
  · exact shard_5449_5467 n (by omega) hhi

private theorem shard_5468_5486 (n : ℕ) (hlo : 5468 ≤ n) (hhi : n ≤ 5486) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5468 19 = true from rfl) hlo (by omega)

private theorem shard_5487_5505 (n : ℕ) (hlo : 5487 ≤ n) (hhi : n ≤ 5505) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5487 19 = true from rfl) hlo (by omega)

private theorem shard_5468_5505 (n : ℕ) (hlo : 5468 ≤ n) (hhi : n ≤ 5505) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5486
  · exact shard_5468_5486 n hlo h
  · exact shard_5487_5505 n (by omega) hhi

private theorem shard_5429_5505 (n : ℕ) (hlo : 5429 ≤ n) (hhi : n ≤ 5505) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5467
  · exact shard_5429_5467 n hlo h
  · exact shard_5468_5505 n (by omega) hhi

private theorem shard_5351_5505 (n : ℕ) (hlo : 5351 ≤ n) (hhi : n ≤ 5505) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5428
  · exact shard_5351_5428 n hlo h
  · exact shard_5429_5505 n (by omega) hhi

private theorem shard_5506_5525 (n : ℕ) (hlo : 5506 ≤ n) (hhi : n ≤ 5525) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5506 20 = true from rfl) hlo (by omega)

private theorem shard_5526_5544 (n : ℕ) (hlo : 5526 ≤ n) (hhi : n ≤ 5544) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5526 19 = true from rfl) hlo (by omega)

private theorem shard_5506_5544 (n : ℕ) (hlo : 5506 ≤ n) (hhi : n ≤ 5544) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5525
  · exact shard_5506_5525 n hlo h
  · exact shard_5526_5544 n (by omega) hhi

private theorem shard_5545_5564 (n : ℕ) (hlo : 5545 ≤ n) (hhi : n ≤ 5564) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5545 20 = true from rfl) hlo (by omega)

private theorem shard_5565_5583 (n : ℕ) (hlo : 5565 ≤ n) (hhi : n ≤ 5583) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5565 19 = true from rfl) hlo (by omega)

private theorem shard_5545_5583 (n : ℕ) (hlo : 5545 ≤ n) (hhi : n ≤ 5583) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5564
  · exact shard_5545_5564 n hlo h
  · exact shard_5565_5583 n (by omega) hhi

private theorem shard_5506_5583 (n : ℕ) (hlo : 5506 ≤ n) (hhi : n ≤ 5583) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5544
  · exact shard_5506_5544 n hlo h
  · exact shard_5545_5583 n (by omega) hhi

private theorem shard_5584_5603 (n : ℕ) (hlo : 5584 ≤ n) (hhi : n ≤ 5603) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5584 20 = true from rfl) hlo (by omega)

private theorem shard_5604_5622 (n : ℕ) (hlo : 5604 ≤ n) (hhi : n ≤ 5622) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5604 19 = true from rfl) hlo (by omega)

private theorem shard_5584_5622 (n : ℕ) (hlo : 5584 ≤ n) (hhi : n ≤ 5622) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5603
  · exact shard_5584_5603 n hlo h
  · exact shard_5604_5622 n (by omega) hhi

private theorem shard_5623_5641 (n : ℕ) (hlo : 5623 ≤ n) (hhi : n ≤ 5641) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5623 19 = true from rfl) hlo (by omega)

private theorem shard_5642_5660 (n : ℕ) (hlo : 5642 ≤ n) (hhi : n ≤ 5660) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5642 19 = true from rfl) hlo (by omega)

private theorem shard_5623_5660 (n : ℕ) (hlo : 5623 ≤ n) (hhi : n ≤ 5660) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5641
  · exact shard_5623_5641 n hlo h
  · exact shard_5642_5660 n (by omega) hhi

private theorem shard_5584_5660 (n : ℕ) (hlo : 5584 ≤ n) (hhi : n ≤ 5660) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5622
  · exact shard_5584_5622 n hlo h
  · exact shard_5623_5660 n (by omega) hhi

private theorem shard_5506_5660 (n : ℕ) (hlo : 5506 ≤ n) (hhi : n ≤ 5660) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5583
  · exact shard_5506_5583 n hlo h
  · exact shard_5584_5660 n (by omega) hhi

private theorem shard_5351_5660 (n : ℕ) (hlo : 5351 ≤ n) (hhi : n ≤ 5660) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5505
  · exact shard_5351_5505 n hlo h
  · exact shard_5506_5660 n (by omega) hhi

private theorem shard_5041_5660 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5660) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5350
  · exact shard_5041_5350 n hlo h
  · exact shard_5351_5660 n (by omega) hhi

private theorem shard_5661_5680 (n : ℕ) (hlo : 5661 ≤ n) (hhi : n ≤ 5680) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5661 20 = true from rfl) hlo (by omega)

private theorem shard_5681_5699 (n : ℕ) (hlo : 5681 ≤ n) (hhi : n ≤ 5699) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5681 19 = true from rfl) hlo (by omega)

private theorem shard_5661_5699 (n : ℕ) (hlo : 5661 ≤ n) (hhi : n ≤ 5699) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5680
  · exact shard_5661_5680 n hlo h
  · exact shard_5681_5699 n (by omega) hhi

private theorem shard_5700_5719 (n : ℕ) (hlo : 5700 ≤ n) (hhi : n ≤ 5719) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5700 20 = true from rfl) hlo (by omega)

private theorem shard_5720_5738 (n : ℕ) (hlo : 5720 ≤ n) (hhi : n ≤ 5738) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5720 19 = true from rfl) hlo (by omega)

private theorem shard_5700_5738 (n : ℕ) (hlo : 5700 ≤ n) (hhi : n ≤ 5738) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5719
  · exact shard_5700_5719 n hlo h
  · exact shard_5720_5738 n (by omega) hhi

private theorem shard_5661_5738 (n : ℕ) (hlo : 5661 ≤ n) (hhi : n ≤ 5738) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5699
  · exact shard_5661_5699 n hlo h
  · exact shard_5700_5738 n (by omega) hhi

private theorem shard_5739_5758 (n : ℕ) (hlo : 5739 ≤ n) (hhi : n ≤ 5758) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5739 20 = true from rfl) hlo (by omega)

private theorem shard_5759_5777 (n : ℕ) (hlo : 5759 ≤ n) (hhi : n ≤ 5777) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5759 19 = true from rfl) hlo (by omega)

private theorem shard_5739_5777 (n : ℕ) (hlo : 5739 ≤ n) (hhi : n ≤ 5777) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5758
  · exact shard_5739_5758 n hlo h
  · exact shard_5759_5777 n (by omega) hhi

private theorem shard_5778_5796 (n : ℕ) (hlo : 5778 ≤ n) (hhi : n ≤ 5796) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5778 19 = true from rfl) hlo (by omega)

private theorem shard_5797_5815 (n : ℕ) (hlo : 5797 ≤ n) (hhi : n ≤ 5815) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5797 19 = true from rfl) hlo (by omega)

private theorem shard_5778_5815 (n : ℕ) (hlo : 5778 ≤ n) (hhi : n ≤ 5815) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5796
  · exact shard_5778_5796 n hlo h
  · exact shard_5797_5815 n (by omega) hhi

private theorem shard_5739_5815 (n : ℕ) (hlo : 5739 ≤ n) (hhi : n ≤ 5815) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5777
  · exact shard_5739_5777 n hlo h
  · exact shard_5778_5815 n (by omega) hhi

private theorem shard_5661_5815 (n : ℕ) (hlo : 5661 ≤ n) (hhi : n ≤ 5815) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5738
  · exact shard_5661_5738 n hlo h
  · exact shard_5739_5815 n (by omega) hhi

private theorem shard_5816_5835 (n : ℕ) (hlo : 5816 ≤ n) (hhi : n ≤ 5835) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5816 20 = true from rfl) hlo (by omega)

private theorem shard_5836_5854 (n : ℕ) (hlo : 5836 ≤ n) (hhi : n ≤ 5854) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5836 19 = true from rfl) hlo (by omega)

private theorem shard_5816_5854 (n : ℕ) (hlo : 5816 ≤ n) (hhi : n ≤ 5854) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5835
  · exact shard_5816_5835 n hlo h
  · exact shard_5836_5854 n (by omega) hhi

private theorem shard_5855_5874 (n : ℕ) (hlo : 5855 ≤ n) (hhi : n ≤ 5874) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5855 20 = true from rfl) hlo (by omega)

private theorem shard_5875_5893 (n : ℕ) (hlo : 5875 ≤ n) (hhi : n ≤ 5893) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5875 19 = true from rfl) hlo (by omega)

private theorem shard_5855_5893 (n : ℕ) (hlo : 5855 ≤ n) (hhi : n ≤ 5893) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5874
  · exact shard_5855_5874 n hlo h
  · exact shard_5875_5893 n (by omega) hhi

private theorem shard_5816_5893 (n : ℕ) (hlo : 5816 ≤ n) (hhi : n ≤ 5893) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5854
  · exact shard_5816_5854 n hlo h
  · exact shard_5855_5893 n (by omega) hhi

private theorem shard_5894_5913 (n : ℕ) (hlo : 5894 ≤ n) (hhi : n ≤ 5913) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5894 20 = true from rfl) hlo (by omega)

private theorem shard_5914_5932 (n : ℕ) (hlo : 5914 ≤ n) (hhi : n ≤ 5932) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5914 19 = true from rfl) hlo (by omega)

private theorem shard_5894_5932 (n : ℕ) (hlo : 5894 ≤ n) (hhi : n ≤ 5932) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5913
  · exact shard_5894_5913 n hlo h
  · exact shard_5914_5932 n (by omega) hhi

private theorem shard_5933_5951 (n : ℕ) (hlo : 5933 ≤ n) (hhi : n ≤ 5951) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5933 19 = true from rfl) hlo (by omega)

private theorem shard_5952_5970 (n : ℕ) (hlo : 5952 ≤ n) (hhi : n ≤ 5970) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5952 19 = true from rfl) hlo (by omega)

private theorem shard_5933_5970 (n : ℕ) (hlo : 5933 ≤ n) (hhi : n ≤ 5970) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5951
  · exact shard_5933_5951 n hlo h
  · exact shard_5952_5970 n (by omega) hhi

private theorem shard_5894_5970 (n : ℕ) (hlo : 5894 ≤ n) (hhi : n ≤ 5970) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5932
  · exact shard_5894_5932 n hlo h
  · exact shard_5933_5970 n (by omega) hhi

private theorem shard_5816_5970 (n : ℕ) (hlo : 5816 ≤ n) (hhi : n ≤ 5970) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5893
  · exact shard_5816_5893 n hlo h
  · exact shard_5894_5970 n (by omega) hhi

private theorem shard_5661_5970 (n : ℕ) (hlo : 5661 ≤ n) (hhi : n ≤ 5970) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5815
  · exact shard_5661_5815 n hlo h
  · exact shard_5816_5970 n (by omega) hhi

private theorem shard_5971_5990 (n : ℕ) (hlo : 5971 ≤ n) (hhi : n ≤ 5990) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5971 20 = true from rfl) hlo (by omega)

private theorem shard_5991_6009 (n : ℕ) (hlo : 5991 ≤ n) (hhi : n ≤ 6009) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 5991 19 = true from rfl) hlo (by omega)

private theorem shard_5971_6009 (n : ℕ) (hlo : 5971 ≤ n) (hhi : n ≤ 6009) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5990
  · exact shard_5971_5990 n hlo h
  · exact shard_5991_6009 n (by omega) hhi

private theorem shard_6010_6029 (n : ℕ) (hlo : 6010 ≤ n) (hhi : n ≤ 6029) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6010 20 = true from rfl) hlo (by omega)

private theorem shard_6030_6048 (n : ℕ) (hlo : 6030 ≤ n) (hhi : n ≤ 6048) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6030 19 = true from rfl) hlo (by omega)

private theorem shard_6010_6048 (n : ℕ) (hlo : 6010 ≤ n) (hhi : n ≤ 6048) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6029
  · exact shard_6010_6029 n hlo h
  · exact shard_6030_6048 n (by omega) hhi

private theorem shard_5971_6048 (n : ℕ) (hlo : 5971 ≤ n) (hhi : n ≤ 6048) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6009
  · exact shard_5971_6009 n hlo h
  · exact shard_6010_6048 n (by omega) hhi

private theorem shard_6049_6068 (n : ℕ) (hlo : 6049 ≤ n) (hhi : n ≤ 6068) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6049 20 = true from rfl) hlo (by omega)

private theorem shard_6069_6087 (n : ℕ) (hlo : 6069 ≤ n) (hhi : n ≤ 6087) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6069 19 = true from rfl) hlo (by omega)

private theorem shard_6049_6087 (n : ℕ) (hlo : 6049 ≤ n) (hhi : n ≤ 6087) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6068
  · exact shard_6049_6068 n hlo h
  · exact shard_6069_6087 n (by omega) hhi

private theorem shard_6088_6106 (n : ℕ) (hlo : 6088 ≤ n) (hhi : n ≤ 6106) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6088 19 = true from rfl) hlo (by omega)

private theorem shard_6107_6125 (n : ℕ) (hlo : 6107 ≤ n) (hhi : n ≤ 6125) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6107 19 = true from rfl) hlo (by omega)

private theorem shard_6088_6125 (n : ℕ) (hlo : 6088 ≤ n) (hhi : n ≤ 6125) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6106
  · exact shard_6088_6106 n hlo h
  · exact shard_6107_6125 n (by omega) hhi

private theorem shard_6049_6125 (n : ℕ) (hlo : 6049 ≤ n) (hhi : n ≤ 6125) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6087
  · exact shard_6049_6087 n hlo h
  · exact shard_6088_6125 n (by omega) hhi

private theorem shard_5971_6125 (n : ℕ) (hlo : 5971 ≤ n) (hhi : n ≤ 6125) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6048
  · exact shard_5971_6048 n hlo h
  · exact shard_6049_6125 n (by omega) hhi

private theorem shard_6126_6145 (n : ℕ) (hlo : 6126 ≤ n) (hhi : n ≤ 6145) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6126 20 = true from rfl) hlo (by omega)

private theorem shard_6146_6164 (n : ℕ) (hlo : 6146 ≤ n) (hhi : n ≤ 6164) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6146 19 = true from rfl) hlo (by omega)

private theorem shard_6126_6164 (n : ℕ) (hlo : 6126 ≤ n) (hhi : n ≤ 6164) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6145
  · exact shard_6126_6145 n hlo h
  · exact shard_6146_6164 n (by omega) hhi

private theorem shard_6165_6184 (n : ℕ) (hlo : 6165 ≤ n) (hhi : n ≤ 6184) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6165 20 = true from rfl) hlo (by omega)

private theorem shard_6185_6203 (n : ℕ) (hlo : 6185 ≤ n) (hhi : n ≤ 6203) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6185 19 = true from rfl) hlo (by omega)

private theorem shard_6165_6203 (n : ℕ) (hlo : 6165 ≤ n) (hhi : n ≤ 6203) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6184
  · exact shard_6165_6184 n hlo h
  · exact shard_6185_6203 n (by omega) hhi

private theorem shard_6126_6203 (n : ℕ) (hlo : 6126 ≤ n) (hhi : n ≤ 6203) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6164
  · exact shard_6126_6164 n hlo h
  · exact shard_6165_6203 n (by omega) hhi

private theorem shard_6204_6223 (n : ℕ) (hlo : 6204 ≤ n) (hhi : n ≤ 6223) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6204 20 = true from rfl) hlo (by omega)

private theorem shard_6224_6242 (n : ℕ) (hlo : 6224 ≤ n) (hhi : n ≤ 6242) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6224 19 = true from rfl) hlo (by omega)

private theorem shard_6204_6242 (n : ℕ) (hlo : 6204 ≤ n) (hhi : n ≤ 6242) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6223
  · exact shard_6204_6223 n hlo h
  · exact shard_6224_6242 n (by omega) hhi

private theorem shard_6243_6261 (n : ℕ) (hlo : 6243 ≤ n) (hhi : n ≤ 6261) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6243 19 = true from rfl) hlo (by omega)

private theorem shard_6262_6280 (n : ℕ) (hlo : 6262 ≤ n) (hhi : n ≤ 6280) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6262 19 = true from rfl) hlo (by omega)

private theorem shard_6243_6280 (n : ℕ) (hlo : 6243 ≤ n) (hhi : n ≤ 6280) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6261
  · exact shard_6243_6261 n hlo h
  · exact shard_6262_6280 n (by omega) hhi

private theorem shard_6204_6280 (n : ℕ) (hlo : 6204 ≤ n) (hhi : n ≤ 6280) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6242
  · exact shard_6204_6242 n hlo h
  · exact shard_6243_6280 n (by omega) hhi

private theorem shard_6126_6280 (n : ℕ) (hlo : 6126 ≤ n) (hhi : n ≤ 6280) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6203
  · exact shard_6126_6203 n hlo h
  · exact shard_6204_6280 n (by omega) hhi

private theorem shard_5971_6280 (n : ℕ) (hlo : 5971 ≤ n) (hhi : n ≤ 6280) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6125
  · exact shard_5971_6125 n hlo h
  · exact shard_6126_6280 n (by omega) hhi

private theorem shard_5661_6280 (n : ℕ) (hlo : 5661 ≤ n) (hhi : n ≤ 6280) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5970
  · exact shard_5661_5970 n hlo h
  · exact shard_5971_6280 n (by omega) hhi

private theorem shard_5041_6280 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 6280) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 5660
  · exact shard_5041_5660 n hlo h
  · exact shard_5661_6280 n (by omega) hhi

private theorem shard_6281_6300 (n : ℕ) (hlo : 6281 ≤ n) (hhi : n ≤ 6300) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6281 20 = true from rfl) hlo (by omega)

private theorem shard_6301_6319 (n : ℕ) (hlo : 6301 ≤ n) (hhi : n ≤ 6319) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6301 19 = true from rfl) hlo (by omega)

private theorem shard_6281_6319 (n : ℕ) (hlo : 6281 ≤ n) (hhi : n ≤ 6319) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6300
  · exact shard_6281_6300 n hlo h
  · exact shard_6301_6319 n (by omega) hhi

private theorem shard_6320_6339 (n : ℕ) (hlo : 6320 ≤ n) (hhi : n ≤ 6339) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6320 20 = true from rfl) hlo (by omega)

private theorem shard_6340_6358 (n : ℕ) (hlo : 6340 ≤ n) (hhi : n ≤ 6358) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6340 19 = true from rfl) hlo (by omega)

private theorem shard_6320_6358 (n : ℕ) (hlo : 6320 ≤ n) (hhi : n ≤ 6358) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6339
  · exact shard_6320_6339 n hlo h
  · exact shard_6340_6358 n (by omega) hhi

private theorem shard_6281_6358 (n : ℕ) (hlo : 6281 ≤ n) (hhi : n ≤ 6358) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6319
  · exact shard_6281_6319 n hlo h
  · exact shard_6320_6358 n (by omega) hhi

private theorem shard_6359_6378 (n : ℕ) (hlo : 6359 ≤ n) (hhi : n ≤ 6378) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6359 20 = true from rfl) hlo (by omega)

private theorem shard_6379_6397 (n : ℕ) (hlo : 6379 ≤ n) (hhi : n ≤ 6397) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6379 19 = true from rfl) hlo (by omega)

private theorem shard_6359_6397 (n : ℕ) (hlo : 6359 ≤ n) (hhi : n ≤ 6397) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6378
  · exact shard_6359_6378 n hlo h
  · exact shard_6379_6397 n (by omega) hhi

private theorem shard_6398_6416 (n : ℕ) (hlo : 6398 ≤ n) (hhi : n ≤ 6416) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6398 19 = true from rfl) hlo (by omega)

private theorem shard_6417_6435 (n : ℕ) (hlo : 6417 ≤ n) (hhi : n ≤ 6435) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6417 19 = true from rfl) hlo (by omega)

private theorem shard_6398_6435 (n : ℕ) (hlo : 6398 ≤ n) (hhi : n ≤ 6435) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6416
  · exact shard_6398_6416 n hlo h
  · exact shard_6417_6435 n (by omega) hhi

private theorem shard_6359_6435 (n : ℕ) (hlo : 6359 ≤ n) (hhi : n ≤ 6435) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6397
  · exact shard_6359_6397 n hlo h
  · exact shard_6398_6435 n (by omega) hhi

private theorem shard_6281_6435 (n : ℕ) (hlo : 6281 ≤ n) (hhi : n ≤ 6435) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6358
  · exact shard_6281_6358 n hlo h
  · exact shard_6359_6435 n (by omega) hhi

private theorem shard_6436_6455 (n : ℕ) (hlo : 6436 ≤ n) (hhi : n ≤ 6455) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6436 20 = true from rfl) hlo (by omega)

private theorem shard_6456_6474 (n : ℕ) (hlo : 6456 ≤ n) (hhi : n ≤ 6474) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6456 19 = true from rfl) hlo (by omega)

private theorem shard_6436_6474 (n : ℕ) (hlo : 6436 ≤ n) (hhi : n ≤ 6474) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6455
  · exact shard_6436_6455 n hlo h
  · exact shard_6456_6474 n (by omega) hhi

private theorem shard_6475_6494 (n : ℕ) (hlo : 6475 ≤ n) (hhi : n ≤ 6494) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6475 20 = true from rfl) hlo (by omega)

private theorem shard_6495_6513 (n : ℕ) (hlo : 6495 ≤ n) (hhi : n ≤ 6513) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6495 19 = true from rfl) hlo (by omega)

private theorem shard_6475_6513 (n : ℕ) (hlo : 6475 ≤ n) (hhi : n ≤ 6513) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6494
  · exact shard_6475_6494 n hlo h
  · exact shard_6495_6513 n (by omega) hhi

private theorem shard_6436_6513 (n : ℕ) (hlo : 6436 ≤ n) (hhi : n ≤ 6513) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6474
  · exact shard_6436_6474 n hlo h
  · exact shard_6475_6513 n (by omega) hhi

private theorem shard_6514_6533 (n : ℕ) (hlo : 6514 ≤ n) (hhi : n ≤ 6533) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6514 20 = true from rfl) hlo (by omega)

private theorem shard_6534_6552 (n : ℕ) (hlo : 6534 ≤ n) (hhi : n ≤ 6552) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6534 19 = true from rfl) hlo (by omega)

private theorem shard_6514_6552 (n : ℕ) (hlo : 6514 ≤ n) (hhi : n ≤ 6552) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6533
  · exact shard_6514_6533 n hlo h
  · exact shard_6534_6552 n (by omega) hhi

private theorem shard_6553_6571 (n : ℕ) (hlo : 6553 ≤ n) (hhi : n ≤ 6571) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6553 19 = true from rfl) hlo (by omega)

private theorem shard_6572_6590 (n : ℕ) (hlo : 6572 ≤ n) (hhi : n ≤ 6590) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6572 19 = true from rfl) hlo (by omega)

private theorem shard_6553_6590 (n : ℕ) (hlo : 6553 ≤ n) (hhi : n ≤ 6590) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6571
  · exact shard_6553_6571 n hlo h
  · exact shard_6572_6590 n (by omega) hhi

private theorem shard_6514_6590 (n : ℕ) (hlo : 6514 ≤ n) (hhi : n ≤ 6590) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6552
  · exact shard_6514_6552 n hlo h
  · exact shard_6553_6590 n (by omega) hhi

private theorem shard_6436_6590 (n : ℕ) (hlo : 6436 ≤ n) (hhi : n ≤ 6590) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6513
  · exact shard_6436_6513 n hlo h
  · exact shard_6514_6590 n (by omega) hhi

private theorem shard_6281_6590 (n : ℕ) (hlo : 6281 ≤ n) (hhi : n ≤ 6590) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6435
  · exact shard_6281_6435 n hlo h
  · exact shard_6436_6590 n (by omega) hhi

private theorem shard_6591_6610 (n : ℕ) (hlo : 6591 ≤ n) (hhi : n ≤ 6610) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6591 20 = true from rfl) hlo (by omega)

private theorem shard_6611_6629 (n : ℕ) (hlo : 6611 ≤ n) (hhi : n ≤ 6629) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6611 19 = true from rfl) hlo (by omega)

private theorem shard_6591_6629 (n : ℕ) (hlo : 6591 ≤ n) (hhi : n ≤ 6629) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6610
  · exact shard_6591_6610 n hlo h
  · exact shard_6611_6629 n (by omega) hhi

private theorem shard_6630_6649 (n : ℕ) (hlo : 6630 ≤ n) (hhi : n ≤ 6649) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6630 20 = true from rfl) hlo (by omega)

private theorem shard_6650_6668 (n : ℕ) (hlo : 6650 ≤ n) (hhi : n ≤ 6668) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6650 19 = true from rfl) hlo (by omega)

private theorem shard_6630_6668 (n : ℕ) (hlo : 6630 ≤ n) (hhi : n ≤ 6668) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6649
  · exact shard_6630_6649 n hlo h
  · exact shard_6650_6668 n (by omega) hhi

private theorem shard_6591_6668 (n : ℕ) (hlo : 6591 ≤ n) (hhi : n ≤ 6668) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6629
  · exact shard_6591_6629 n hlo h
  · exact shard_6630_6668 n (by omega) hhi

private theorem shard_6669_6688 (n : ℕ) (hlo : 6669 ≤ n) (hhi : n ≤ 6688) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6669 20 = true from rfl) hlo (by omega)

private theorem shard_6689_6707 (n : ℕ) (hlo : 6689 ≤ n) (hhi : n ≤ 6707) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6689 19 = true from rfl) hlo (by omega)

private theorem shard_6669_6707 (n : ℕ) (hlo : 6669 ≤ n) (hhi : n ≤ 6707) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6688
  · exact shard_6669_6688 n hlo h
  · exact shard_6689_6707 n (by omega) hhi

private theorem shard_6708_6726 (n : ℕ) (hlo : 6708 ≤ n) (hhi : n ≤ 6726) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6708 19 = true from rfl) hlo (by omega)

private theorem shard_6727_6745 (n : ℕ) (hlo : 6727 ≤ n) (hhi : n ≤ 6745) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6727 19 = true from rfl) hlo (by omega)

private theorem shard_6708_6745 (n : ℕ) (hlo : 6708 ≤ n) (hhi : n ≤ 6745) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6726
  · exact shard_6708_6726 n hlo h
  · exact shard_6727_6745 n (by omega) hhi

private theorem shard_6669_6745 (n : ℕ) (hlo : 6669 ≤ n) (hhi : n ≤ 6745) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6707
  · exact shard_6669_6707 n hlo h
  · exact shard_6708_6745 n (by omega) hhi

private theorem shard_6591_6745 (n : ℕ) (hlo : 6591 ≤ n) (hhi : n ≤ 6745) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6668
  · exact shard_6591_6668 n hlo h
  · exact shard_6669_6745 n (by omega) hhi

private theorem shard_6746_6765 (n : ℕ) (hlo : 6746 ≤ n) (hhi : n ≤ 6765) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6746 20 = true from rfl) hlo (by omega)

private theorem shard_6766_6784 (n : ℕ) (hlo : 6766 ≤ n) (hhi : n ≤ 6784) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6766 19 = true from rfl) hlo (by omega)

private theorem shard_6746_6784 (n : ℕ) (hlo : 6746 ≤ n) (hhi : n ≤ 6784) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6765
  · exact shard_6746_6765 n hlo h
  · exact shard_6766_6784 n (by omega) hhi

private theorem shard_6785_6804 (n : ℕ) (hlo : 6785 ≤ n) (hhi : n ≤ 6804) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6785 20 = true from rfl) hlo (by omega)

private theorem shard_6805_6823 (n : ℕ) (hlo : 6805 ≤ n) (hhi : n ≤ 6823) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6805 19 = true from rfl) hlo (by omega)

private theorem shard_6785_6823 (n : ℕ) (hlo : 6785 ≤ n) (hhi : n ≤ 6823) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6804
  · exact shard_6785_6804 n hlo h
  · exact shard_6805_6823 n (by omega) hhi

private theorem shard_6746_6823 (n : ℕ) (hlo : 6746 ≤ n) (hhi : n ≤ 6823) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6784
  · exact shard_6746_6784 n hlo h
  · exact shard_6785_6823 n (by omega) hhi

private theorem shard_6824_6843 (n : ℕ) (hlo : 6824 ≤ n) (hhi : n ≤ 6843) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6824 20 = true from rfl) hlo (by omega)

private theorem shard_6844_6862 (n : ℕ) (hlo : 6844 ≤ n) (hhi : n ≤ 6862) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6844 19 = true from rfl) hlo (by omega)

private theorem shard_6824_6862 (n : ℕ) (hlo : 6824 ≤ n) (hhi : n ≤ 6862) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6843
  · exact shard_6824_6843 n hlo h
  · exact shard_6844_6862 n (by omega) hhi

private theorem shard_6863_6881 (n : ℕ) (hlo : 6863 ≤ n) (hhi : n ≤ 6881) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6863 19 = true from rfl) hlo (by omega)

private theorem shard_6882_6900 (n : ℕ) (hlo : 6882 ≤ n) (hhi : n ≤ 6900) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6882 19 = true from rfl) hlo (by omega)

private theorem shard_6863_6900 (n : ℕ) (hlo : 6863 ≤ n) (hhi : n ≤ 6900) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6881
  · exact shard_6863_6881 n hlo h
  · exact shard_6882_6900 n (by omega) hhi

private theorem shard_6824_6900 (n : ℕ) (hlo : 6824 ≤ n) (hhi : n ≤ 6900) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6862
  · exact shard_6824_6862 n hlo h
  · exact shard_6863_6900 n (by omega) hhi

private theorem shard_6746_6900 (n : ℕ) (hlo : 6746 ≤ n) (hhi : n ≤ 6900) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6823
  · exact shard_6746_6823 n hlo h
  · exact shard_6824_6900 n (by omega) hhi

private theorem shard_6591_6900 (n : ℕ) (hlo : 6591 ≤ n) (hhi : n ≤ 6900) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6745
  · exact shard_6591_6745 n hlo h
  · exact shard_6746_6900 n (by omega) hhi

private theorem shard_6281_6900 (n : ℕ) (hlo : 6281 ≤ n) (hhi : n ≤ 6900) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6590
  · exact shard_6281_6590 n hlo h
  · exact shard_6591_6900 n (by omega) hhi

private theorem shard_6901_6920 (n : ℕ) (hlo : 6901 ≤ n) (hhi : n ≤ 6920) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6901 20 = true from rfl) hlo (by omega)

private theorem shard_6921_6939 (n : ℕ) (hlo : 6921 ≤ n) (hhi : n ≤ 6939) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6921 19 = true from rfl) hlo (by omega)

private theorem shard_6901_6939 (n : ℕ) (hlo : 6901 ≤ n) (hhi : n ≤ 6939) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6920
  · exact shard_6901_6920 n hlo h
  · exact shard_6921_6939 n (by omega) hhi

private theorem shard_6940_6959 (n : ℕ) (hlo : 6940 ≤ n) (hhi : n ≤ 6959) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6940 20 = true from rfl) hlo (by omega)

private theorem shard_6960_6978 (n : ℕ) (hlo : 6960 ≤ n) (hhi : n ≤ 6978) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6960 19 = true from rfl) hlo (by omega)

private theorem shard_6940_6978 (n : ℕ) (hlo : 6940 ≤ n) (hhi : n ≤ 6978) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6959
  · exact shard_6940_6959 n hlo h
  · exact shard_6960_6978 n (by omega) hhi

private theorem shard_6901_6978 (n : ℕ) (hlo : 6901 ≤ n) (hhi : n ≤ 6978) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6939
  · exact shard_6901_6939 n hlo h
  · exact shard_6940_6978 n (by omega) hhi

private theorem shard_6979_6998 (n : ℕ) (hlo : 6979 ≤ n) (hhi : n ≤ 6998) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6979 20 = true from rfl) hlo (by omega)

private theorem shard_6999_7017 (n : ℕ) (hlo : 6999 ≤ n) (hhi : n ≤ 7017) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 6999 19 = true from rfl) hlo (by omega)

private theorem shard_6979_7017 (n : ℕ) (hlo : 6979 ≤ n) (hhi : n ≤ 7017) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6998
  · exact shard_6979_6998 n hlo h
  · exact shard_6999_7017 n (by omega) hhi

private theorem shard_7018_7036 (n : ℕ) (hlo : 7018 ≤ n) (hhi : n ≤ 7036) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7018 19 = true from rfl) hlo (by omega)

private theorem shard_7037_7055 (n : ℕ) (hlo : 7037 ≤ n) (hhi : n ≤ 7055) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7037 19 = true from rfl) hlo (by omega)

private theorem shard_7018_7055 (n : ℕ) (hlo : 7018 ≤ n) (hhi : n ≤ 7055) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7036
  · exact shard_7018_7036 n hlo h
  · exact shard_7037_7055 n (by omega) hhi

private theorem shard_6979_7055 (n : ℕ) (hlo : 6979 ≤ n) (hhi : n ≤ 7055) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7017
  · exact shard_6979_7017 n hlo h
  · exact shard_7018_7055 n (by omega) hhi

private theorem shard_6901_7055 (n : ℕ) (hlo : 6901 ≤ n) (hhi : n ≤ 7055) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6978
  · exact shard_6901_6978 n hlo h
  · exact shard_6979_7055 n (by omega) hhi

private theorem shard_7056_7075 (n : ℕ) (hlo : 7056 ≤ n) (hhi : n ≤ 7075) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7056 20 = true from rfl) hlo (by omega)

private theorem shard_7076_7094 (n : ℕ) (hlo : 7076 ≤ n) (hhi : n ≤ 7094) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7076 19 = true from rfl) hlo (by omega)

private theorem shard_7056_7094 (n : ℕ) (hlo : 7056 ≤ n) (hhi : n ≤ 7094) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7075
  · exact shard_7056_7075 n hlo h
  · exact shard_7076_7094 n (by omega) hhi

private theorem shard_7095_7114 (n : ℕ) (hlo : 7095 ≤ n) (hhi : n ≤ 7114) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7095 20 = true from rfl) hlo (by omega)

private theorem shard_7115_7133 (n : ℕ) (hlo : 7115 ≤ n) (hhi : n ≤ 7133) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7115 19 = true from rfl) hlo (by omega)

private theorem shard_7095_7133 (n : ℕ) (hlo : 7095 ≤ n) (hhi : n ≤ 7133) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7114
  · exact shard_7095_7114 n hlo h
  · exact shard_7115_7133 n (by omega) hhi

private theorem shard_7056_7133 (n : ℕ) (hlo : 7056 ≤ n) (hhi : n ≤ 7133) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7094
  · exact shard_7056_7094 n hlo h
  · exact shard_7095_7133 n (by omega) hhi

private theorem shard_7134_7153 (n : ℕ) (hlo : 7134 ≤ n) (hhi : n ≤ 7153) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7134 20 = true from rfl) hlo (by omega)

private theorem shard_7154_7172 (n : ℕ) (hlo : 7154 ≤ n) (hhi : n ≤ 7172) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7154 19 = true from rfl) hlo (by omega)

private theorem shard_7134_7172 (n : ℕ) (hlo : 7134 ≤ n) (hhi : n ≤ 7172) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7153
  · exact shard_7134_7153 n hlo h
  · exact shard_7154_7172 n (by omega) hhi

private theorem shard_7173_7191 (n : ℕ) (hlo : 7173 ≤ n) (hhi : n ≤ 7191) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7173 19 = true from rfl) hlo (by omega)

private theorem shard_7192_7210 (n : ℕ) (hlo : 7192 ≤ n) (hhi : n ≤ 7210) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7192 19 = true from rfl) hlo (by omega)

private theorem shard_7173_7210 (n : ℕ) (hlo : 7173 ≤ n) (hhi : n ≤ 7210) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7191
  · exact shard_7173_7191 n hlo h
  · exact shard_7192_7210 n (by omega) hhi

private theorem shard_7134_7210 (n : ℕ) (hlo : 7134 ≤ n) (hhi : n ≤ 7210) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7172
  · exact shard_7134_7172 n hlo h
  · exact shard_7173_7210 n (by omega) hhi

private theorem shard_7056_7210 (n : ℕ) (hlo : 7056 ≤ n) (hhi : n ≤ 7210) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7133
  · exact shard_7056_7133 n hlo h
  · exact shard_7134_7210 n (by omega) hhi

private theorem shard_6901_7210 (n : ℕ) (hlo : 6901 ≤ n) (hhi : n ≤ 7210) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7055
  · exact shard_6901_7055 n hlo h
  · exact shard_7056_7210 n (by omega) hhi

private theorem shard_7211_7230 (n : ℕ) (hlo : 7211 ≤ n) (hhi : n ≤ 7230) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7211 20 = true from rfl) hlo (by omega)

private theorem shard_7231_7249 (n : ℕ) (hlo : 7231 ≤ n) (hhi : n ≤ 7249) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7231 19 = true from rfl) hlo (by omega)

private theorem shard_7211_7249 (n : ℕ) (hlo : 7211 ≤ n) (hhi : n ≤ 7249) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7230
  · exact shard_7211_7230 n hlo h
  · exact shard_7231_7249 n (by omega) hhi

private theorem shard_7250_7269 (n : ℕ) (hlo : 7250 ≤ n) (hhi : n ≤ 7269) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7250 20 = true from rfl) hlo (by omega)

private theorem shard_7270_7288 (n : ℕ) (hlo : 7270 ≤ n) (hhi : n ≤ 7288) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7270 19 = true from rfl) hlo (by omega)

private theorem shard_7250_7288 (n : ℕ) (hlo : 7250 ≤ n) (hhi : n ≤ 7288) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7269
  · exact shard_7250_7269 n hlo h
  · exact shard_7270_7288 n (by omega) hhi

private theorem shard_7211_7288 (n : ℕ) (hlo : 7211 ≤ n) (hhi : n ≤ 7288) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7249
  · exact shard_7211_7249 n hlo h
  · exact shard_7250_7288 n (by omega) hhi

private theorem shard_7289_7308 (n : ℕ) (hlo : 7289 ≤ n) (hhi : n ≤ 7308) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7289 20 = true from rfl) hlo (by omega)

private theorem shard_7309_7327 (n : ℕ) (hlo : 7309 ≤ n) (hhi : n ≤ 7327) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7309 19 = true from rfl) hlo (by omega)

private theorem shard_7289_7327 (n : ℕ) (hlo : 7289 ≤ n) (hhi : n ≤ 7327) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7308
  · exact shard_7289_7308 n hlo h
  · exact shard_7309_7327 n (by omega) hhi

private theorem shard_7328_7346 (n : ℕ) (hlo : 7328 ≤ n) (hhi : n ≤ 7346) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7328 19 = true from rfl) hlo (by omega)

private theorem shard_7347_7365 (n : ℕ) (hlo : 7347 ≤ n) (hhi : n ≤ 7365) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7347 19 = true from rfl) hlo (by omega)

private theorem shard_7328_7365 (n : ℕ) (hlo : 7328 ≤ n) (hhi : n ≤ 7365) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7346
  · exact shard_7328_7346 n hlo h
  · exact shard_7347_7365 n (by omega) hhi

private theorem shard_7289_7365 (n : ℕ) (hlo : 7289 ≤ n) (hhi : n ≤ 7365) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7327
  · exact shard_7289_7327 n hlo h
  · exact shard_7328_7365 n (by omega) hhi

private theorem shard_7211_7365 (n : ℕ) (hlo : 7211 ≤ n) (hhi : n ≤ 7365) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7288
  · exact shard_7211_7288 n hlo h
  · exact shard_7289_7365 n (by omega) hhi

private theorem shard_7366_7385 (n : ℕ) (hlo : 7366 ≤ n) (hhi : n ≤ 7385) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7366 20 = true from rfl) hlo (by omega)

private theorem shard_7386_7404 (n : ℕ) (hlo : 7386 ≤ n) (hhi : n ≤ 7404) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7386 19 = true from rfl) hlo (by omega)

private theorem shard_7366_7404 (n : ℕ) (hlo : 7366 ≤ n) (hhi : n ≤ 7404) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7385
  · exact shard_7366_7385 n hlo h
  · exact shard_7386_7404 n (by omega) hhi

private theorem shard_7405_7424 (n : ℕ) (hlo : 7405 ≤ n) (hhi : n ≤ 7424) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7405 20 = true from rfl) hlo (by omega)

private theorem shard_7425_7443 (n : ℕ) (hlo : 7425 ≤ n) (hhi : n ≤ 7443) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7425 19 = true from rfl) hlo (by omega)

private theorem shard_7405_7443 (n : ℕ) (hlo : 7405 ≤ n) (hhi : n ≤ 7443) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7424
  · exact shard_7405_7424 n hlo h
  · exact shard_7425_7443 n (by omega) hhi

private theorem shard_7366_7443 (n : ℕ) (hlo : 7366 ≤ n) (hhi : n ≤ 7443) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7404
  · exact shard_7366_7404 n hlo h
  · exact shard_7405_7443 n (by omega) hhi

private theorem shard_7444_7463 (n : ℕ) (hlo : 7444 ≤ n) (hhi : n ≤ 7463) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7444 20 = true from rfl) hlo (by omega)

private theorem shard_7464_7482 (n : ℕ) (hlo : 7464 ≤ n) (hhi : n ≤ 7482) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7464 19 = true from rfl) hlo (by omega)

private theorem shard_7444_7482 (n : ℕ) (hlo : 7444 ≤ n) (hhi : n ≤ 7482) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7463
  · exact shard_7444_7463 n hlo h
  · exact shard_7464_7482 n (by omega) hhi

private theorem shard_7483_7501 (n : ℕ) (hlo : 7483 ≤ n) (hhi : n ≤ 7501) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7483 19 = true from rfl) hlo (by omega)

private theorem shard_7502_7520 (n : ℕ) (hlo : 7502 ≤ n) (hhi : n ≤ 7520) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7502 19 = true from rfl) hlo (by omega)

private theorem shard_7483_7520 (n : ℕ) (hlo : 7483 ≤ n) (hhi : n ≤ 7520) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7501
  · exact shard_7483_7501 n hlo h
  · exact shard_7502_7520 n (by omega) hhi

private theorem shard_7444_7520 (n : ℕ) (hlo : 7444 ≤ n) (hhi : n ≤ 7520) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7482
  · exact shard_7444_7482 n hlo h
  · exact shard_7483_7520 n (by omega) hhi

private theorem shard_7366_7520 (n : ℕ) (hlo : 7366 ≤ n) (hhi : n ≤ 7520) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7443
  · exact shard_7366_7443 n hlo h
  · exact shard_7444_7520 n (by omega) hhi

private theorem shard_7211_7520 (n : ℕ) (hlo : 7211 ≤ n) (hhi : n ≤ 7520) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7365
  · exact shard_7211_7365 n hlo h
  · exact shard_7366_7520 n (by omega) hhi

private theorem shard_6901_7520 (n : ℕ) (hlo : 6901 ≤ n) (hhi : n ≤ 7520) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7210
  · exact shard_6901_7210 n hlo h
  · exact shard_7211_7520 n (by omega) hhi

private theorem shard_6281_7520 (n : ℕ) (hlo : 6281 ≤ n) (hhi : n ≤ 7520) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6900
  · exact shard_6281_6900 n hlo h
  · exact shard_6901_7520 n (by omega) hhi

private theorem shard_5041_7520 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 7520) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 6280
  · exact shard_5041_6280 n hlo h
  · exact shard_6281_7520 n (by omega) hhi

private theorem shard_7521_7540 (n : ℕ) (hlo : 7521 ≤ n) (hhi : n ≤ 7540) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7521 20 = true from rfl) hlo (by omega)

private theorem shard_7541_7559 (n : ℕ) (hlo : 7541 ≤ n) (hhi : n ≤ 7559) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7541 19 = true from rfl) hlo (by omega)

private theorem shard_7521_7559 (n : ℕ) (hlo : 7521 ≤ n) (hhi : n ≤ 7559) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7540
  · exact shard_7521_7540 n hlo h
  · exact shard_7541_7559 n (by omega) hhi

private theorem shard_7560_7579 (n : ℕ) (hlo : 7560 ≤ n) (hhi : n ≤ 7579) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7560 20 = true from rfl) hlo (by omega)

private theorem shard_7580_7598 (n : ℕ) (hlo : 7580 ≤ n) (hhi : n ≤ 7598) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7580 19 = true from rfl) hlo (by omega)

private theorem shard_7560_7598 (n : ℕ) (hlo : 7560 ≤ n) (hhi : n ≤ 7598) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7579
  · exact shard_7560_7579 n hlo h
  · exact shard_7580_7598 n (by omega) hhi

private theorem shard_7521_7598 (n : ℕ) (hlo : 7521 ≤ n) (hhi : n ≤ 7598) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7559
  · exact shard_7521_7559 n hlo h
  · exact shard_7560_7598 n (by omega) hhi

private theorem shard_7599_7618 (n : ℕ) (hlo : 7599 ≤ n) (hhi : n ≤ 7618) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7599 20 = true from rfl) hlo (by omega)

private theorem shard_7619_7637 (n : ℕ) (hlo : 7619 ≤ n) (hhi : n ≤ 7637) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7619 19 = true from rfl) hlo (by omega)

private theorem shard_7599_7637 (n : ℕ) (hlo : 7599 ≤ n) (hhi : n ≤ 7637) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7618
  · exact shard_7599_7618 n hlo h
  · exact shard_7619_7637 n (by omega) hhi

private theorem shard_7638_7656 (n : ℕ) (hlo : 7638 ≤ n) (hhi : n ≤ 7656) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7638 19 = true from rfl) hlo (by omega)

private theorem shard_7657_7675 (n : ℕ) (hlo : 7657 ≤ n) (hhi : n ≤ 7675) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7657 19 = true from rfl) hlo (by omega)

private theorem shard_7638_7675 (n : ℕ) (hlo : 7638 ≤ n) (hhi : n ≤ 7675) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7656
  · exact shard_7638_7656 n hlo h
  · exact shard_7657_7675 n (by omega) hhi

private theorem shard_7599_7675 (n : ℕ) (hlo : 7599 ≤ n) (hhi : n ≤ 7675) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7637
  · exact shard_7599_7637 n hlo h
  · exact shard_7638_7675 n (by omega) hhi

private theorem shard_7521_7675 (n : ℕ) (hlo : 7521 ≤ n) (hhi : n ≤ 7675) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7598
  · exact shard_7521_7598 n hlo h
  · exact shard_7599_7675 n (by omega) hhi

private theorem shard_7676_7695 (n : ℕ) (hlo : 7676 ≤ n) (hhi : n ≤ 7695) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7676 20 = true from rfl) hlo (by omega)

private theorem shard_7696_7714 (n : ℕ) (hlo : 7696 ≤ n) (hhi : n ≤ 7714) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7696 19 = true from rfl) hlo (by omega)

private theorem shard_7676_7714 (n : ℕ) (hlo : 7676 ≤ n) (hhi : n ≤ 7714) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7695
  · exact shard_7676_7695 n hlo h
  · exact shard_7696_7714 n (by omega) hhi

private theorem shard_7715_7734 (n : ℕ) (hlo : 7715 ≤ n) (hhi : n ≤ 7734) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7715 20 = true from rfl) hlo (by omega)

private theorem shard_7735_7753 (n : ℕ) (hlo : 7735 ≤ n) (hhi : n ≤ 7753) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7735 19 = true from rfl) hlo (by omega)

private theorem shard_7715_7753 (n : ℕ) (hlo : 7715 ≤ n) (hhi : n ≤ 7753) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7734
  · exact shard_7715_7734 n hlo h
  · exact shard_7735_7753 n (by omega) hhi

private theorem shard_7676_7753 (n : ℕ) (hlo : 7676 ≤ n) (hhi : n ≤ 7753) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7714
  · exact shard_7676_7714 n hlo h
  · exact shard_7715_7753 n (by omega) hhi

private theorem shard_7754_7773 (n : ℕ) (hlo : 7754 ≤ n) (hhi : n ≤ 7773) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7754 20 = true from rfl) hlo (by omega)

private theorem shard_7774_7792 (n : ℕ) (hlo : 7774 ≤ n) (hhi : n ≤ 7792) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7774 19 = true from rfl) hlo (by omega)

private theorem shard_7754_7792 (n : ℕ) (hlo : 7754 ≤ n) (hhi : n ≤ 7792) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7773
  · exact shard_7754_7773 n hlo h
  · exact shard_7774_7792 n (by omega) hhi

private theorem shard_7793_7811 (n : ℕ) (hlo : 7793 ≤ n) (hhi : n ≤ 7811) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7793 19 = true from rfl) hlo (by omega)

private theorem shard_7812_7830 (n : ℕ) (hlo : 7812 ≤ n) (hhi : n ≤ 7830) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7812 19 = true from rfl) hlo (by omega)

private theorem shard_7793_7830 (n : ℕ) (hlo : 7793 ≤ n) (hhi : n ≤ 7830) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7811
  · exact shard_7793_7811 n hlo h
  · exact shard_7812_7830 n (by omega) hhi

private theorem shard_7754_7830 (n : ℕ) (hlo : 7754 ≤ n) (hhi : n ≤ 7830) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7792
  · exact shard_7754_7792 n hlo h
  · exact shard_7793_7830 n (by omega) hhi

private theorem shard_7676_7830 (n : ℕ) (hlo : 7676 ≤ n) (hhi : n ≤ 7830) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7753
  · exact shard_7676_7753 n hlo h
  · exact shard_7754_7830 n (by omega) hhi

private theorem shard_7521_7830 (n : ℕ) (hlo : 7521 ≤ n) (hhi : n ≤ 7830) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7675
  · exact shard_7521_7675 n hlo h
  · exact shard_7676_7830 n (by omega) hhi

private theorem shard_7831_7850 (n : ℕ) (hlo : 7831 ≤ n) (hhi : n ≤ 7850) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7831 20 = true from rfl) hlo (by omega)

private theorem shard_7851_7869 (n : ℕ) (hlo : 7851 ≤ n) (hhi : n ≤ 7869) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7851 19 = true from rfl) hlo (by omega)

private theorem shard_7831_7869 (n : ℕ) (hlo : 7831 ≤ n) (hhi : n ≤ 7869) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7850
  · exact shard_7831_7850 n hlo h
  · exact shard_7851_7869 n (by omega) hhi

private theorem shard_7870_7889 (n : ℕ) (hlo : 7870 ≤ n) (hhi : n ≤ 7889) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7870 20 = true from rfl) hlo (by omega)

private theorem shard_7890_7908 (n : ℕ) (hlo : 7890 ≤ n) (hhi : n ≤ 7908) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7890 19 = true from rfl) hlo (by omega)

private theorem shard_7870_7908 (n : ℕ) (hlo : 7870 ≤ n) (hhi : n ≤ 7908) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7889
  · exact shard_7870_7889 n hlo h
  · exact shard_7890_7908 n (by omega) hhi

private theorem shard_7831_7908 (n : ℕ) (hlo : 7831 ≤ n) (hhi : n ≤ 7908) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7869
  · exact shard_7831_7869 n hlo h
  · exact shard_7870_7908 n (by omega) hhi

private theorem shard_7909_7928 (n : ℕ) (hlo : 7909 ≤ n) (hhi : n ≤ 7928) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7909 20 = true from rfl) hlo (by omega)

private theorem shard_7929_7947 (n : ℕ) (hlo : 7929 ≤ n) (hhi : n ≤ 7947) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7929 19 = true from rfl) hlo (by omega)

private theorem shard_7909_7947 (n : ℕ) (hlo : 7909 ≤ n) (hhi : n ≤ 7947) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7928
  · exact shard_7909_7928 n hlo h
  · exact shard_7929_7947 n (by omega) hhi

private theorem shard_7948_7966 (n : ℕ) (hlo : 7948 ≤ n) (hhi : n ≤ 7966) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7948 19 = true from rfl) hlo (by omega)

private theorem shard_7967_7985 (n : ℕ) (hlo : 7967 ≤ n) (hhi : n ≤ 7985) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7967 19 = true from rfl) hlo (by omega)

private theorem shard_7948_7985 (n : ℕ) (hlo : 7948 ≤ n) (hhi : n ≤ 7985) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7966
  · exact shard_7948_7966 n hlo h
  · exact shard_7967_7985 n (by omega) hhi

private theorem shard_7909_7985 (n : ℕ) (hlo : 7909 ≤ n) (hhi : n ≤ 7985) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7947
  · exact shard_7909_7947 n hlo h
  · exact shard_7948_7985 n (by omega) hhi

private theorem shard_7831_7985 (n : ℕ) (hlo : 7831 ≤ n) (hhi : n ≤ 7985) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7908
  · exact shard_7831_7908 n hlo h
  · exact shard_7909_7985 n (by omega) hhi

private theorem shard_7986_8005 (n : ℕ) (hlo : 7986 ≤ n) (hhi : n ≤ 8005) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 7986 20 = true from rfl) hlo (by omega)

private theorem shard_8006_8024 (n : ℕ) (hlo : 8006 ≤ n) (hhi : n ≤ 8024) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8006 19 = true from rfl) hlo (by omega)

private theorem shard_7986_8024 (n : ℕ) (hlo : 7986 ≤ n) (hhi : n ≤ 8024) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8005
  · exact shard_7986_8005 n hlo h
  · exact shard_8006_8024 n (by omega) hhi

private theorem shard_8025_8044 (n : ℕ) (hlo : 8025 ≤ n) (hhi : n ≤ 8044) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8025 20 = true from rfl) hlo (by omega)

private theorem shard_8045_8063 (n : ℕ) (hlo : 8045 ≤ n) (hhi : n ≤ 8063) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8045 19 = true from rfl) hlo (by omega)

private theorem shard_8025_8063 (n : ℕ) (hlo : 8025 ≤ n) (hhi : n ≤ 8063) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8044
  · exact shard_8025_8044 n hlo h
  · exact shard_8045_8063 n (by omega) hhi

private theorem shard_7986_8063 (n : ℕ) (hlo : 7986 ≤ n) (hhi : n ≤ 8063) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8024
  · exact shard_7986_8024 n hlo h
  · exact shard_8025_8063 n (by omega) hhi

private theorem shard_8064_8083 (n : ℕ) (hlo : 8064 ≤ n) (hhi : n ≤ 8083) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8064 20 = true from rfl) hlo (by omega)

private theorem shard_8084_8102 (n : ℕ) (hlo : 8084 ≤ n) (hhi : n ≤ 8102) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8084 19 = true from rfl) hlo (by omega)

private theorem shard_8064_8102 (n : ℕ) (hlo : 8064 ≤ n) (hhi : n ≤ 8102) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8083
  · exact shard_8064_8083 n hlo h
  · exact shard_8084_8102 n (by omega) hhi

private theorem shard_8103_8121 (n : ℕ) (hlo : 8103 ≤ n) (hhi : n ≤ 8121) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8103 19 = true from rfl) hlo (by omega)

private theorem shard_8122_8140 (n : ℕ) (hlo : 8122 ≤ n) (hhi : n ≤ 8140) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8122 19 = true from rfl) hlo (by omega)

private theorem shard_8103_8140 (n : ℕ) (hlo : 8103 ≤ n) (hhi : n ≤ 8140) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8121
  · exact shard_8103_8121 n hlo h
  · exact shard_8122_8140 n (by omega) hhi

private theorem shard_8064_8140 (n : ℕ) (hlo : 8064 ≤ n) (hhi : n ≤ 8140) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8102
  · exact shard_8064_8102 n hlo h
  · exact shard_8103_8140 n (by omega) hhi

private theorem shard_7986_8140 (n : ℕ) (hlo : 7986 ≤ n) (hhi : n ≤ 8140) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8063
  · exact shard_7986_8063 n hlo h
  · exact shard_8064_8140 n (by omega) hhi

private theorem shard_7831_8140 (n : ℕ) (hlo : 7831 ≤ n) (hhi : n ≤ 8140) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7985
  · exact shard_7831_7985 n hlo h
  · exact shard_7986_8140 n (by omega) hhi

private theorem shard_7521_8140 (n : ℕ) (hlo : 7521 ≤ n) (hhi : n ≤ 8140) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7830
  · exact shard_7521_7830 n hlo h
  · exact shard_7831_8140 n (by omega) hhi

private theorem shard_8141_8160 (n : ℕ) (hlo : 8141 ≤ n) (hhi : n ≤ 8160) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8141 20 = true from rfl) hlo (by omega)

private theorem shard_8161_8179 (n : ℕ) (hlo : 8161 ≤ n) (hhi : n ≤ 8179) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8161 19 = true from rfl) hlo (by omega)

private theorem shard_8141_8179 (n : ℕ) (hlo : 8141 ≤ n) (hhi : n ≤ 8179) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8160
  · exact shard_8141_8160 n hlo h
  · exact shard_8161_8179 n (by omega) hhi

private theorem shard_8180_8199 (n : ℕ) (hlo : 8180 ≤ n) (hhi : n ≤ 8199) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8180 20 = true from rfl) hlo (by omega)

private theorem shard_8200_8218 (n : ℕ) (hlo : 8200 ≤ n) (hhi : n ≤ 8218) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8200 19 = true from rfl) hlo (by omega)

private theorem shard_8180_8218 (n : ℕ) (hlo : 8180 ≤ n) (hhi : n ≤ 8218) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8199
  · exact shard_8180_8199 n hlo h
  · exact shard_8200_8218 n (by omega) hhi

private theorem shard_8141_8218 (n : ℕ) (hlo : 8141 ≤ n) (hhi : n ≤ 8218) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8179
  · exact shard_8141_8179 n hlo h
  · exact shard_8180_8218 n (by omega) hhi

private theorem shard_8219_8238 (n : ℕ) (hlo : 8219 ≤ n) (hhi : n ≤ 8238) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8219 20 = true from rfl) hlo (by omega)

private theorem shard_8239_8257 (n : ℕ) (hlo : 8239 ≤ n) (hhi : n ≤ 8257) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8239 19 = true from rfl) hlo (by omega)

private theorem shard_8219_8257 (n : ℕ) (hlo : 8219 ≤ n) (hhi : n ≤ 8257) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8238
  · exact shard_8219_8238 n hlo h
  · exact shard_8239_8257 n (by omega) hhi

private theorem shard_8258_8276 (n : ℕ) (hlo : 8258 ≤ n) (hhi : n ≤ 8276) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8258 19 = true from rfl) hlo (by omega)

private theorem shard_8277_8295 (n : ℕ) (hlo : 8277 ≤ n) (hhi : n ≤ 8295) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8277 19 = true from rfl) hlo (by omega)

private theorem shard_8258_8295 (n : ℕ) (hlo : 8258 ≤ n) (hhi : n ≤ 8295) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8276
  · exact shard_8258_8276 n hlo h
  · exact shard_8277_8295 n (by omega) hhi

private theorem shard_8219_8295 (n : ℕ) (hlo : 8219 ≤ n) (hhi : n ≤ 8295) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8257
  · exact shard_8219_8257 n hlo h
  · exact shard_8258_8295 n (by omega) hhi

private theorem shard_8141_8295 (n : ℕ) (hlo : 8141 ≤ n) (hhi : n ≤ 8295) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8218
  · exact shard_8141_8218 n hlo h
  · exact shard_8219_8295 n (by omega) hhi

private theorem shard_8296_8315 (n : ℕ) (hlo : 8296 ≤ n) (hhi : n ≤ 8315) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8296 20 = true from rfl) hlo (by omega)

private theorem shard_8316_8334 (n : ℕ) (hlo : 8316 ≤ n) (hhi : n ≤ 8334) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8316 19 = true from rfl) hlo (by omega)

private theorem shard_8296_8334 (n : ℕ) (hlo : 8296 ≤ n) (hhi : n ≤ 8334) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8315
  · exact shard_8296_8315 n hlo h
  · exact shard_8316_8334 n (by omega) hhi

private theorem shard_8335_8354 (n : ℕ) (hlo : 8335 ≤ n) (hhi : n ≤ 8354) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8335 20 = true from rfl) hlo (by omega)

private theorem shard_8355_8373 (n : ℕ) (hlo : 8355 ≤ n) (hhi : n ≤ 8373) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8355 19 = true from rfl) hlo (by omega)

private theorem shard_8335_8373 (n : ℕ) (hlo : 8335 ≤ n) (hhi : n ≤ 8373) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8354
  · exact shard_8335_8354 n hlo h
  · exact shard_8355_8373 n (by omega) hhi

private theorem shard_8296_8373 (n : ℕ) (hlo : 8296 ≤ n) (hhi : n ≤ 8373) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8334
  · exact shard_8296_8334 n hlo h
  · exact shard_8335_8373 n (by omega) hhi

private theorem shard_8374_8393 (n : ℕ) (hlo : 8374 ≤ n) (hhi : n ≤ 8393) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8374 20 = true from rfl) hlo (by omega)

private theorem shard_8394_8412 (n : ℕ) (hlo : 8394 ≤ n) (hhi : n ≤ 8412) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8394 19 = true from rfl) hlo (by omega)

private theorem shard_8374_8412 (n : ℕ) (hlo : 8374 ≤ n) (hhi : n ≤ 8412) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8393
  · exact shard_8374_8393 n hlo h
  · exact shard_8394_8412 n (by omega) hhi

private theorem shard_8413_8431 (n : ℕ) (hlo : 8413 ≤ n) (hhi : n ≤ 8431) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8413 19 = true from rfl) hlo (by omega)

private theorem shard_8432_8450 (n : ℕ) (hlo : 8432 ≤ n) (hhi : n ≤ 8450) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8432 19 = true from rfl) hlo (by omega)

private theorem shard_8413_8450 (n : ℕ) (hlo : 8413 ≤ n) (hhi : n ≤ 8450) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8431
  · exact shard_8413_8431 n hlo h
  · exact shard_8432_8450 n (by omega) hhi

private theorem shard_8374_8450 (n : ℕ) (hlo : 8374 ≤ n) (hhi : n ≤ 8450) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8412
  · exact shard_8374_8412 n hlo h
  · exact shard_8413_8450 n (by omega) hhi

private theorem shard_8296_8450 (n : ℕ) (hlo : 8296 ≤ n) (hhi : n ≤ 8450) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8373
  · exact shard_8296_8373 n hlo h
  · exact shard_8374_8450 n (by omega) hhi

private theorem shard_8141_8450 (n : ℕ) (hlo : 8141 ≤ n) (hhi : n ≤ 8450) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8295
  · exact shard_8141_8295 n hlo h
  · exact shard_8296_8450 n (by omega) hhi

private theorem shard_8451_8470 (n : ℕ) (hlo : 8451 ≤ n) (hhi : n ≤ 8470) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8451 20 = true from rfl) hlo (by omega)

private theorem shard_8471_8489 (n : ℕ) (hlo : 8471 ≤ n) (hhi : n ≤ 8489) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8471 19 = true from rfl) hlo (by omega)

private theorem shard_8451_8489 (n : ℕ) (hlo : 8451 ≤ n) (hhi : n ≤ 8489) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8470
  · exact shard_8451_8470 n hlo h
  · exact shard_8471_8489 n (by omega) hhi

private theorem shard_8490_8509 (n : ℕ) (hlo : 8490 ≤ n) (hhi : n ≤ 8509) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8490 20 = true from rfl) hlo (by omega)

private theorem shard_8510_8528 (n : ℕ) (hlo : 8510 ≤ n) (hhi : n ≤ 8528) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8510 19 = true from rfl) hlo (by omega)

private theorem shard_8490_8528 (n : ℕ) (hlo : 8490 ≤ n) (hhi : n ≤ 8528) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8509
  · exact shard_8490_8509 n hlo h
  · exact shard_8510_8528 n (by omega) hhi

private theorem shard_8451_8528 (n : ℕ) (hlo : 8451 ≤ n) (hhi : n ≤ 8528) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8489
  · exact shard_8451_8489 n hlo h
  · exact shard_8490_8528 n (by omega) hhi

private theorem shard_8529_8548 (n : ℕ) (hlo : 8529 ≤ n) (hhi : n ≤ 8548) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8529 20 = true from rfl) hlo (by omega)

private theorem shard_8549_8567 (n : ℕ) (hlo : 8549 ≤ n) (hhi : n ≤ 8567) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8549 19 = true from rfl) hlo (by omega)

private theorem shard_8529_8567 (n : ℕ) (hlo : 8529 ≤ n) (hhi : n ≤ 8567) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8548
  · exact shard_8529_8548 n hlo h
  · exact shard_8549_8567 n (by omega) hhi

private theorem shard_8568_8586 (n : ℕ) (hlo : 8568 ≤ n) (hhi : n ≤ 8586) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8568 19 = true from rfl) hlo (by omega)

private theorem shard_8587_8605 (n : ℕ) (hlo : 8587 ≤ n) (hhi : n ≤ 8605) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8587 19 = true from rfl) hlo (by omega)

private theorem shard_8568_8605 (n : ℕ) (hlo : 8568 ≤ n) (hhi : n ≤ 8605) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8586
  · exact shard_8568_8586 n hlo h
  · exact shard_8587_8605 n (by omega) hhi

private theorem shard_8529_8605 (n : ℕ) (hlo : 8529 ≤ n) (hhi : n ≤ 8605) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8567
  · exact shard_8529_8567 n hlo h
  · exact shard_8568_8605 n (by omega) hhi

private theorem shard_8451_8605 (n : ℕ) (hlo : 8451 ≤ n) (hhi : n ≤ 8605) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8528
  · exact shard_8451_8528 n hlo h
  · exact shard_8529_8605 n (by omega) hhi

private theorem shard_8606_8625 (n : ℕ) (hlo : 8606 ≤ n) (hhi : n ≤ 8625) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8606 20 = true from rfl) hlo (by omega)

private theorem shard_8626_8644 (n : ℕ) (hlo : 8626 ≤ n) (hhi : n ≤ 8644) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8626 19 = true from rfl) hlo (by omega)

private theorem shard_8606_8644 (n : ℕ) (hlo : 8606 ≤ n) (hhi : n ≤ 8644) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8625
  · exact shard_8606_8625 n hlo h
  · exact shard_8626_8644 n (by omega) hhi

private theorem shard_8645_8664 (n : ℕ) (hlo : 8645 ≤ n) (hhi : n ≤ 8664) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8645 20 = true from rfl) hlo (by omega)

private theorem shard_8665_8683 (n : ℕ) (hlo : 8665 ≤ n) (hhi : n ≤ 8683) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8665 19 = true from rfl) hlo (by omega)

private theorem shard_8645_8683 (n : ℕ) (hlo : 8645 ≤ n) (hhi : n ≤ 8683) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8664
  · exact shard_8645_8664 n hlo h
  · exact shard_8665_8683 n (by omega) hhi

private theorem shard_8606_8683 (n : ℕ) (hlo : 8606 ≤ n) (hhi : n ≤ 8683) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8644
  · exact shard_8606_8644 n hlo h
  · exact shard_8645_8683 n (by omega) hhi

private theorem shard_8684_8703 (n : ℕ) (hlo : 8684 ≤ n) (hhi : n ≤ 8703) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8684 20 = true from rfl) hlo (by omega)

private theorem shard_8704_8722 (n : ℕ) (hlo : 8704 ≤ n) (hhi : n ≤ 8722) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8704 19 = true from rfl) hlo (by omega)

private theorem shard_8684_8722 (n : ℕ) (hlo : 8684 ≤ n) (hhi : n ≤ 8722) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8703
  · exact shard_8684_8703 n hlo h
  · exact shard_8704_8722 n (by omega) hhi

private theorem shard_8723_8741 (n : ℕ) (hlo : 8723 ≤ n) (hhi : n ≤ 8741) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8723 19 = true from rfl) hlo (by omega)

private theorem shard_8742_8760 (n : ℕ) (hlo : 8742 ≤ n) (hhi : n ≤ 8760) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8742 19 = true from rfl) hlo (by omega)

private theorem shard_8723_8760 (n : ℕ) (hlo : 8723 ≤ n) (hhi : n ≤ 8760) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8741
  · exact shard_8723_8741 n hlo h
  · exact shard_8742_8760 n (by omega) hhi

private theorem shard_8684_8760 (n : ℕ) (hlo : 8684 ≤ n) (hhi : n ≤ 8760) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8722
  · exact shard_8684_8722 n hlo h
  · exact shard_8723_8760 n (by omega) hhi

private theorem shard_8606_8760 (n : ℕ) (hlo : 8606 ≤ n) (hhi : n ≤ 8760) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8683
  · exact shard_8606_8683 n hlo h
  · exact shard_8684_8760 n (by omega) hhi

private theorem shard_8451_8760 (n : ℕ) (hlo : 8451 ≤ n) (hhi : n ≤ 8760) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8605
  · exact shard_8451_8605 n hlo h
  · exact shard_8606_8760 n (by omega) hhi

private theorem shard_8141_8760 (n : ℕ) (hlo : 8141 ≤ n) (hhi : n ≤ 8760) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8450
  · exact shard_8141_8450 n hlo h
  · exact shard_8451_8760 n (by omega) hhi

private theorem shard_7521_8760 (n : ℕ) (hlo : 7521 ≤ n) (hhi : n ≤ 8760) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8140
  · exact shard_7521_8140 n hlo h
  · exact shard_8141_8760 n (by omega) hhi

private theorem shard_8761_8780 (n : ℕ) (hlo : 8761 ≤ n) (hhi : n ≤ 8780) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8761 20 = true from rfl) hlo (by omega)

private theorem shard_8781_8799 (n : ℕ) (hlo : 8781 ≤ n) (hhi : n ≤ 8799) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8781 19 = true from rfl) hlo (by omega)

private theorem shard_8761_8799 (n : ℕ) (hlo : 8761 ≤ n) (hhi : n ≤ 8799) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8780
  · exact shard_8761_8780 n hlo h
  · exact shard_8781_8799 n (by omega) hhi

private theorem shard_8800_8819 (n : ℕ) (hlo : 8800 ≤ n) (hhi : n ≤ 8819) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8800 20 = true from rfl) hlo (by omega)

private theorem shard_8820_8838 (n : ℕ) (hlo : 8820 ≤ n) (hhi : n ≤ 8838) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8820 19 = true from rfl) hlo (by omega)

private theorem shard_8800_8838 (n : ℕ) (hlo : 8800 ≤ n) (hhi : n ≤ 8838) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8819
  · exact shard_8800_8819 n hlo h
  · exact shard_8820_8838 n (by omega) hhi

private theorem shard_8761_8838 (n : ℕ) (hlo : 8761 ≤ n) (hhi : n ≤ 8838) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8799
  · exact shard_8761_8799 n hlo h
  · exact shard_8800_8838 n (by omega) hhi

private theorem shard_8839_8858 (n : ℕ) (hlo : 8839 ≤ n) (hhi : n ≤ 8858) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8839 20 = true from rfl) hlo (by omega)

private theorem shard_8859_8877 (n : ℕ) (hlo : 8859 ≤ n) (hhi : n ≤ 8877) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8859 19 = true from rfl) hlo (by omega)

private theorem shard_8839_8877 (n : ℕ) (hlo : 8839 ≤ n) (hhi : n ≤ 8877) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8858
  · exact shard_8839_8858 n hlo h
  · exact shard_8859_8877 n (by omega) hhi

private theorem shard_8878_8896 (n : ℕ) (hlo : 8878 ≤ n) (hhi : n ≤ 8896) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8878 19 = true from rfl) hlo (by omega)

private theorem shard_8897_8915 (n : ℕ) (hlo : 8897 ≤ n) (hhi : n ≤ 8915) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8897 19 = true from rfl) hlo (by omega)

private theorem shard_8878_8915 (n : ℕ) (hlo : 8878 ≤ n) (hhi : n ≤ 8915) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8896
  · exact shard_8878_8896 n hlo h
  · exact shard_8897_8915 n (by omega) hhi

private theorem shard_8839_8915 (n : ℕ) (hlo : 8839 ≤ n) (hhi : n ≤ 8915) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8877
  · exact shard_8839_8877 n hlo h
  · exact shard_8878_8915 n (by omega) hhi

private theorem shard_8761_8915 (n : ℕ) (hlo : 8761 ≤ n) (hhi : n ≤ 8915) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8838
  · exact shard_8761_8838 n hlo h
  · exact shard_8839_8915 n (by omega) hhi

private theorem shard_8916_8935 (n : ℕ) (hlo : 8916 ≤ n) (hhi : n ≤ 8935) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8916 20 = true from rfl) hlo (by omega)

private theorem shard_8936_8954 (n : ℕ) (hlo : 8936 ≤ n) (hhi : n ≤ 8954) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8936 19 = true from rfl) hlo (by omega)

private theorem shard_8916_8954 (n : ℕ) (hlo : 8916 ≤ n) (hhi : n ≤ 8954) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8935
  · exact shard_8916_8935 n hlo h
  · exact shard_8936_8954 n (by omega) hhi

private theorem shard_8955_8974 (n : ℕ) (hlo : 8955 ≤ n) (hhi : n ≤ 8974) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8955 20 = true from rfl) hlo (by omega)

private theorem shard_8975_8993 (n : ℕ) (hlo : 8975 ≤ n) (hhi : n ≤ 8993) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8975 19 = true from rfl) hlo (by omega)

private theorem shard_8955_8993 (n : ℕ) (hlo : 8955 ≤ n) (hhi : n ≤ 8993) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8974
  · exact shard_8955_8974 n hlo h
  · exact shard_8975_8993 n (by omega) hhi

private theorem shard_8916_8993 (n : ℕ) (hlo : 8916 ≤ n) (hhi : n ≤ 8993) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8954
  · exact shard_8916_8954 n hlo h
  · exact shard_8955_8993 n (by omega) hhi

private theorem shard_8994_9013 (n : ℕ) (hlo : 8994 ≤ n) (hhi : n ≤ 9013) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 8994 20 = true from rfl) hlo (by omega)

private theorem shard_9014_9032 (n : ℕ) (hlo : 9014 ≤ n) (hhi : n ≤ 9032) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9014 19 = true from rfl) hlo (by omega)

private theorem shard_8994_9032 (n : ℕ) (hlo : 8994 ≤ n) (hhi : n ≤ 9032) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9013
  · exact shard_8994_9013 n hlo h
  · exact shard_9014_9032 n (by omega) hhi

private theorem shard_9033_9051 (n : ℕ) (hlo : 9033 ≤ n) (hhi : n ≤ 9051) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9033 19 = true from rfl) hlo (by omega)

private theorem shard_9052_9070 (n : ℕ) (hlo : 9052 ≤ n) (hhi : n ≤ 9070) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9052 19 = true from rfl) hlo (by omega)

private theorem shard_9033_9070 (n : ℕ) (hlo : 9033 ≤ n) (hhi : n ≤ 9070) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9051
  · exact shard_9033_9051 n hlo h
  · exact shard_9052_9070 n (by omega) hhi

private theorem shard_8994_9070 (n : ℕ) (hlo : 8994 ≤ n) (hhi : n ≤ 9070) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9032
  · exact shard_8994_9032 n hlo h
  · exact shard_9033_9070 n (by omega) hhi

private theorem shard_8916_9070 (n : ℕ) (hlo : 8916 ≤ n) (hhi : n ≤ 9070) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8993
  · exact shard_8916_8993 n hlo h
  · exact shard_8994_9070 n (by omega) hhi

private theorem shard_8761_9070 (n : ℕ) (hlo : 8761 ≤ n) (hhi : n ≤ 9070) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8915
  · exact shard_8761_8915 n hlo h
  · exact shard_8916_9070 n (by omega) hhi

private theorem shard_9071_9090 (n : ℕ) (hlo : 9071 ≤ n) (hhi : n ≤ 9090) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9071 20 = true from rfl) hlo (by omega)

private theorem shard_9091_9109 (n : ℕ) (hlo : 9091 ≤ n) (hhi : n ≤ 9109) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9091 19 = true from rfl) hlo (by omega)

private theorem shard_9071_9109 (n : ℕ) (hlo : 9071 ≤ n) (hhi : n ≤ 9109) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9090
  · exact shard_9071_9090 n hlo h
  · exact shard_9091_9109 n (by omega) hhi

private theorem shard_9110_9129 (n : ℕ) (hlo : 9110 ≤ n) (hhi : n ≤ 9129) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9110 20 = true from rfl) hlo (by omega)

private theorem shard_9130_9148 (n : ℕ) (hlo : 9130 ≤ n) (hhi : n ≤ 9148) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9130 19 = true from rfl) hlo (by omega)

private theorem shard_9110_9148 (n : ℕ) (hlo : 9110 ≤ n) (hhi : n ≤ 9148) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9129
  · exact shard_9110_9129 n hlo h
  · exact shard_9130_9148 n (by omega) hhi

private theorem shard_9071_9148 (n : ℕ) (hlo : 9071 ≤ n) (hhi : n ≤ 9148) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9109
  · exact shard_9071_9109 n hlo h
  · exact shard_9110_9148 n (by omega) hhi

private theorem shard_9149_9168 (n : ℕ) (hlo : 9149 ≤ n) (hhi : n ≤ 9168) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9149 20 = true from rfl) hlo (by omega)

private theorem shard_9169_9187 (n : ℕ) (hlo : 9169 ≤ n) (hhi : n ≤ 9187) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9169 19 = true from rfl) hlo (by omega)

private theorem shard_9149_9187 (n : ℕ) (hlo : 9149 ≤ n) (hhi : n ≤ 9187) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9168
  · exact shard_9149_9168 n hlo h
  · exact shard_9169_9187 n (by omega) hhi

private theorem shard_9188_9206 (n : ℕ) (hlo : 9188 ≤ n) (hhi : n ≤ 9206) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9188 19 = true from rfl) hlo (by omega)

private theorem shard_9207_9225 (n : ℕ) (hlo : 9207 ≤ n) (hhi : n ≤ 9225) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9207 19 = true from rfl) hlo (by omega)

private theorem shard_9188_9225 (n : ℕ) (hlo : 9188 ≤ n) (hhi : n ≤ 9225) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9206
  · exact shard_9188_9206 n hlo h
  · exact shard_9207_9225 n (by omega) hhi

private theorem shard_9149_9225 (n : ℕ) (hlo : 9149 ≤ n) (hhi : n ≤ 9225) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9187
  · exact shard_9149_9187 n hlo h
  · exact shard_9188_9225 n (by omega) hhi

private theorem shard_9071_9225 (n : ℕ) (hlo : 9071 ≤ n) (hhi : n ≤ 9225) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9148
  · exact shard_9071_9148 n hlo h
  · exact shard_9149_9225 n (by omega) hhi

private theorem shard_9226_9245 (n : ℕ) (hlo : 9226 ≤ n) (hhi : n ≤ 9245) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9226 20 = true from rfl) hlo (by omega)

private theorem shard_9246_9264 (n : ℕ) (hlo : 9246 ≤ n) (hhi : n ≤ 9264) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9246 19 = true from rfl) hlo (by omega)

private theorem shard_9226_9264 (n : ℕ) (hlo : 9226 ≤ n) (hhi : n ≤ 9264) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9245
  · exact shard_9226_9245 n hlo h
  · exact shard_9246_9264 n (by omega) hhi

private theorem shard_9265_9284 (n : ℕ) (hlo : 9265 ≤ n) (hhi : n ≤ 9284) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9265 20 = true from rfl) hlo (by omega)

private theorem shard_9285_9303 (n : ℕ) (hlo : 9285 ≤ n) (hhi : n ≤ 9303) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9285 19 = true from rfl) hlo (by omega)

private theorem shard_9265_9303 (n : ℕ) (hlo : 9265 ≤ n) (hhi : n ≤ 9303) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9284
  · exact shard_9265_9284 n hlo h
  · exact shard_9285_9303 n (by omega) hhi

private theorem shard_9226_9303 (n : ℕ) (hlo : 9226 ≤ n) (hhi : n ≤ 9303) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9264
  · exact shard_9226_9264 n hlo h
  · exact shard_9265_9303 n (by omega) hhi

private theorem shard_9304_9323 (n : ℕ) (hlo : 9304 ≤ n) (hhi : n ≤ 9323) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9304 20 = true from rfl) hlo (by omega)

private theorem shard_9324_9342 (n : ℕ) (hlo : 9324 ≤ n) (hhi : n ≤ 9342) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9324 19 = true from rfl) hlo (by omega)

private theorem shard_9304_9342 (n : ℕ) (hlo : 9304 ≤ n) (hhi : n ≤ 9342) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9323
  · exact shard_9304_9323 n hlo h
  · exact shard_9324_9342 n (by omega) hhi

private theorem shard_9343_9361 (n : ℕ) (hlo : 9343 ≤ n) (hhi : n ≤ 9361) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9343 19 = true from rfl) hlo (by omega)

private theorem shard_9362_9380 (n : ℕ) (hlo : 9362 ≤ n) (hhi : n ≤ 9380) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9362 19 = true from rfl) hlo (by omega)

private theorem shard_9343_9380 (n : ℕ) (hlo : 9343 ≤ n) (hhi : n ≤ 9380) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9361
  · exact shard_9343_9361 n hlo h
  · exact shard_9362_9380 n (by omega) hhi

private theorem shard_9304_9380 (n : ℕ) (hlo : 9304 ≤ n) (hhi : n ≤ 9380) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9342
  · exact shard_9304_9342 n hlo h
  · exact shard_9343_9380 n (by omega) hhi

private theorem shard_9226_9380 (n : ℕ) (hlo : 9226 ≤ n) (hhi : n ≤ 9380) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9303
  · exact shard_9226_9303 n hlo h
  · exact shard_9304_9380 n (by omega) hhi

private theorem shard_9071_9380 (n : ℕ) (hlo : 9071 ≤ n) (hhi : n ≤ 9380) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9225
  · exact shard_9071_9225 n hlo h
  · exact shard_9226_9380 n (by omega) hhi

private theorem shard_8761_9380 (n : ℕ) (hlo : 8761 ≤ n) (hhi : n ≤ 9380) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9070
  · exact shard_8761_9070 n hlo h
  · exact shard_9071_9380 n (by omega) hhi

private theorem shard_9381_9400 (n : ℕ) (hlo : 9381 ≤ n) (hhi : n ≤ 9400) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9381 20 = true from rfl) hlo (by omega)

private theorem shard_9401_9419 (n : ℕ) (hlo : 9401 ≤ n) (hhi : n ≤ 9419) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9401 19 = true from rfl) hlo (by omega)

private theorem shard_9381_9419 (n : ℕ) (hlo : 9381 ≤ n) (hhi : n ≤ 9419) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9400
  · exact shard_9381_9400 n hlo h
  · exact shard_9401_9419 n (by omega) hhi

private theorem shard_9420_9439 (n : ℕ) (hlo : 9420 ≤ n) (hhi : n ≤ 9439) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9420 20 = true from rfl) hlo (by omega)

private theorem shard_9440_9458 (n : ℕ) (hlo : 9440 ≤ n) (hhi : n ≤ 9458) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9440 19 = true from rfl) hlo (by omega)

private theorem shard_9420_9458 (n : ℕ) (hlo : 9420 ≤ n) (hhi : n ≤ 9458) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9439
  · exact shard_9420_9439 n hlo h
  · exact shard_9440_9458 n (by omega) hhi

private theorem shard_9381_9458 (n : ℕ) (hlo : 9381 ≤ n) (hhi : n ≤ 9458) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9419
  · exact shard_9381_9419 n hlo h
  · exact shard_9420_9458 n (by omega) hhi

private theorem shard_9459_9478 (n : ℕ) (hlo : 9459 ≤ n) (hhi : n ≤ 9478) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9459 20 = true from rfl) hlo (by omega)

private theorem shard_9479_9497 (n : ℕ) (hlo : 9479 ≤ n) (hhi : n ≤ 9497) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9479 19 = true from rfl) hlo (by omega)

private theorem shard_9459_9497 (n : ℕ) (hlo : 9459 ≤ n) (hhi : n ≤ 9497) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9478
  · exact shard_9459_9478 n hlo h
  · exact shard_9479_9497 n (by omega) hhi

private theorem shard_9498_9516 (n : ℕ) (hlo : 9498 ≤ n) (hhi : n ≤ 9516) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9498 19 = true from rfl) hlo (by omega)

private theorem shard_9517_9535 (n : ℕ) (hlo : 9517 ≤ n) (hhi : n ≤ 9535) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9517 19 = true from rfl) hlo (by omega)

private theorem shard_9498_9535 (n : ℕ) (hlo : 9498 ≤ n) (hhi : n ≤ 9535) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9516
  · exact shard_9498_9516 n hlo h
  · exact shard_9517_9535 n (by omega) hhi

private theorem shard_9459_9535 (n : ℕ) (hlo : 9459 ≤ n) (hhi : n ≤ 9535) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9497
  · exact shard_9459_9497 n hlo h
  · exact shard_9498_9535 n (by omega) hhi

private theorem shard_9381_9535 (n : ℕ) (hlo : 9381 ≤ n) (hhi : n ≤ 9535) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9458
  · exact shard_9381_9458 n hlo h
  · exact shard_9459_9535 n (by omega) hhi

private theorem shard_9536_9555 (n : ℕ) (hlo : 9536 ≤ n) (hhi : n ≤ 9555) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9536 20 = true from rfl) hlo (by omega)

private theorem shard_9556_9574 (n : ℕ) (hlo : 9556 ≤ n) (hhi : n ≤ 9574) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9556 19 = true from rfl) hlo (by omega)

private theorem shard_9536_9574 (n : ℕ) (hlo : 9536 ≤ n) (hhi : n ≤ 9574) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9555
  · exact shard_9536_9555 n hlo h
  · exact shard_9556_9574 n (by omega) hhi

private theorem shard_9575_9594 (n : ℕ) (hlo : 9575 ≤ n) (hhi : n ≤ 9594) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9575 20 = true from rfl) hlo (by omega)

private theorem shard_9595_9613 (n : ℕ) (hlo : 9595 ≤ n) (hhi : n ≤ 9613) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9595 19 = true from rfl) hlo (by omega)

private theorem shard_9575_9613 (n : ℕ) (hlo : 9575 ≤ n) (hhi : n ≤ 9613) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9594
  · exact shard_9575_9594 n hlo h
  · exact shard_9595_9613 n (by omega) hhi

private theorem shard_9536_9613 (n : ℕ) (hlo : 9536 ≤ n) (hhi : n ≤ 9613) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9574
  · exact shard_9536_9574 n hlo h
  · exact shard_9575_9613 n (by omega) hhi

private theorem shard_9614_9633 (n : ℕ) (hlo : 9614 ≤ n) (hhi : n ≤ 9633) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9614 20 = true from rfl) hlo (by omega)

private theorem shard_9634_9652 (n : ℕ) (hlo : 9634 ≤ n) (hhi : n ≤ 9652) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9634 19 = true from rfl) hlo (by omega)

private theorem shard_9614_9652 (n : ℕ) (hlo : 9614 ≤ n) (hhi : n ≤ 9652) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9633
  · exact shard_9614_9633 n hlo h
  · exact shard_9634_9652 n (by omega) hhi

private theorem shard_9653_9671 (n : ℕ) (hlo : 9653 ≤ n) (hhi : n ≤ 9671) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9653 19 = true from rfl) hlo (by omega)

private theorem shard_9672_9690 (n : ℕ) (hlo : 9672 ≤ n) (hhi : n ≤ 9690) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9672 19 = true from rfl) hlo (by omega)

private theorem shard_9653_9690 (n : ℕ) (hlo : 9653 ≤ n) (hhi : n ≤ 9690) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9671
  · exact shard_9653_9671 n hlo h
  · exact shard_9672_9690 n (by omega) hhi

private theorem shard_9614_9690 (n : ℕ) (hlo : 9614 ≤ n) (hhi : n ≤ 9690) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9652
  · exact shard_9614_9652 n hlo h
  · exact shard_9653_9690 n (by omega) hhi

private theorem shard_9536_9690 (n : ℕ) (hlo : 9536 ≤ n) (hhi : n ≤ 9690) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9613
  · exact shard_9536_9613 n hlo h
  · exact shard_9614_9690 n (by omega) hhi

private theorem shard_9381_9690 (n : ℕ) (hlo : 9381 ≤ n) (hhi : n ≤ 9690) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9535
  · exact shard_9381_9535 n hlo h
  · exact shard_9536_9690 n (by omega) hhi

private theorem shard_9691_9710 (n : ℕ) (hlo : 9691 ≤ n) (hhi : n ≤ 9710) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9691 20 = true from rfl) hlo (by omega)

private theorem shard_9711_9729 (n : ℕ) (hlo : 9711 ≤ n) (hhi : n ≤ 9729) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9711 19 = true from rfl) hlo (by omega)

private theorem shard_9691_9729 (n : ℕ) (hlo : 9691 ≤ n) (hhi : n ≤ 9729) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9710
  · exact shard_9691_9710 n hlo h
  · exact shard_9711_9729 n (by omega) hhi

private theorem shard_9730_9749 (n : ℕ) (hlo : 9730 ≤ n) (hhi : n ≤ 9749) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9730 20 = true from rfl) hlo (by omega)

private theorem shard_9750_9768 (n : ℕ) (hlo : 9750 ≤ n) (hhi : n ≤ 9768) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9750 19 = true from rfl) hlo (by omega)

private theorem shard_9730_9768 (n : ℕ) (hlo : 9730 ≤ n) (hhi : n ≤ 9768) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9749
  · exact shard_9730_9749 n hlo h
  · exact shard_9750_9768 n (by omega) hhi

private theorem shard_9691_9768 (n : ℕ) (hlo : 9691 ≤ n) (hhi : n ≤ 9768) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9729
  · exact shard_9691_9729 n hlo h
  · exact shard_9730_9768 n (by omega) hhi

private theorem shard_9769_9788 (n : ℕ) (hlo : 9769 ≤ n) (hhi : n ≤ 9788) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9769 20 = true from rfl) hlo (by omega)

private theorem shard_9789_9807 (n : ℕ) (hlo : 9789 ≤ n) (hhi : n ≤ 9807) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9789 19 = true from rfl) hlo (by omega)

private theorem shard_9769_9807 (n : ℕ) (hlo : 9769 ≤ n) (hhi : n ≤ 9807) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9788
  · exact shard_9769_9788 n hlo h
  · exact shard_9789_9807 n (by omega) hhi

private theorem shard_9808_9826 (n : ℕ) (hlo : 9808 ≤ n) (hhi : n ≤ 9826) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9808 19 = true from rfl) hlo (by omega)

private theorem shard_9827_9845 (n : ℕ) (hlo : 9827 ≤ n) (hhi : n ≤ 9845) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9827 19 = true from rfl) hlo (by omega)

private theorem shard_9808_9845 (n : ℕ) (hlo : 9808 ≤ n) (hhi : n ≤ 9845) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9826
  · exact shard_9808_9826 n hlo h
  · exact shard_9827_9845 n (by omega) hhi

private theorem shard_9769_9845 (n : ℕ) (hlo : 9769 ≤ n) (hhi : n ≤ 9845) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9807
  · exact shard_9769_9807 n hlo h
  · exact shard_9808_9845 n (by omega) hhi

private theorem shard_9691_9845 (n : ℕ) (hlo : 9691 ≤ n) (hhi : n ≤ 9845) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9768
  · exact shard_9691_9768 n hlo h
  · exact shard_9769_9845 n (by omega) hhi

private theorem shard_9846_9865 (n : ℕ) (hlo : 9846 ≤ n) (hhi : n ≤ 9865) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9846 20 = true from rfl) hlo (by omega)

private theorem shard_9866_9884 (n : ℕ) (hlo : 9866 ≤ n) (hhi : n ≤ 9884) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9866 19 = true from rfl) hlo (by omega)

private theorem shard_9846_9884 (n : ℕ) (hlo : 9846 ≤ n) (hhi : n ≤ 9884) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9865
  · exact shard_9846_9865 n hlo h
  · exact shard_9866_9884 n (by omega) hhi

private theorem shard_9885_9904 (n : ℕ) (hlo : 9885 ≤ n) (hhi : n ≤ 9904) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9885 20 = true from rfl) hlo (by omega)

private theorem shard_9905_9923 (n : ℕ) (hlo : 9905 ≤ n) (hhi : n ≤ 9923) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9905 19 = true from rfl) hlo (by omega)

private theorem shard_9885_9923 (n : ℕ) (hlo : 9885 ≤ n) (hhi : n ≤ 9923) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9904
  · exact shard_9885_9904 n hlo h
  · exact shard_9905_9923 n (by omega) hhi

private theorem shard_9846_9923 (n : ℕ) (hlo : 9846 ≤ n) (hhi : n ≤ 9923) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9884
  · exact shard_9846_9884 n hlo h
  · exact shard_9885_9923 n (by omega) hhi

private theorem shard_9924_9943 (n : ℕ) (hlo : 9924 ≤ n) (hhi : n ≤ 9943) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9924 20 = true from rfl) hlo (by omega)

private theorem shard_9944_9962 (n : ℕ) (hlo : 9944 ≤ n) (hhi : n ≤ 9962) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9944 19 = true from rfl) hlo (by omega)

private theorem shard_9924_9962 (n : ℕ) (hlo : 9924 ≤ n) (hhi : n ≤ 9962) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9943
  · exact shard_9924_9943 n hlo h
  · exact shard_9944_9962 n (by omega) hhi

private theorem shard_9963_9981 (n : ℕ) (hlo : 9963 ≤ n) (hhi : n ≤ 9981) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9963 19 = true from rfl) hlo (by omega)

private theorem shard_9982_10000 (n : ℕ) (hlo : 9982 ≤ n) (hhi : n ≤ 10000) :
    100 * pairSum n 101 ≤ threshold n * n :=
  check_sound (show checkRange 9982 19 = true from rfl) hlo (by omega)

private theorem shard_9963_10000 (n : ℕ) (hlo : 9963 ≤ n) (hhi : n ≤ 10000) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9981
  · exact shard_9963_9981 n hlo h
  · exact shard_9982_10000 n (by omega) hhi

private theorem shard_9924_10000 (n : ℕ) (hlo : 9924 ≤ n) (hhi : n ≤ 10000) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9962
  · exact shard_9924_9962 n hlo h
  · exact shard_9963_10000 n (by omega) hhi

private theorem shard_9846_10000 (n : ℕ) (hlo : 9846 ≤ n) (hhi : n ≤ 10000) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9923
  · exact shard_9846_9923 n hlo h
  · exact shard_9924_10000 n (by omega) hhi

private theorem shard_9691_10000 (n : ℕ) (hlo : 9691 ≤ n) (hhi : n ≤ 10000) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9845
  · exact shard_9691_9845 n hlo h
  · exact shard_9846_10000 n (by omega) hhi

private theorem shard_9381_10000 (n : ℕ) (hlo : 9381 ≤ n) (hhi : n ≤ 10000) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9690
  · exact shard_9381_9690 n hlo h
  · exact shard_9691_10000 n (by omega) hhi

private theorem shard_8761_10000 (n : ℕ) (hlo : 8761 ≤ n) (hhi : n ≤ 10000) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 9380
  · exact shard_8761_9380 n hlo h
  · exact shard_9381_10000 n (by omega) hhi

private theorem shard_7521_10000 (n : ℕ) (hlo : 7521 ≤ n) (hhi : n ≤ 10000) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 8760
  · exact shard_7521_8760 n hlo h
  · exact shard_8761_10000 n (by omega) hhi

private theorem shard_5041_10000 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 10000) :
    100 * pairSum n 101 ≤ threshold n * n := by
  by_cases h : n ≤ 7520
  · exact shard_5041_7520 n hlo h
  · exact shard_7521_10000 n (by omega) hhi


theorem robin_prefix_10000_ok : RobinLagariasRhDag.Specs.RobinPrefixShard10000Spec := by
  intro n hLo hHi
  apply from_ratio hLo
  rw [← pair_sum_exact (by omega) hHi]
  exact shard_5041_10000 n (by omega) hHi

end RobinLagariasRhDag.RobinPrefixShard10000
