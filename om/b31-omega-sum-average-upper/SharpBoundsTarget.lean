/- CrowdSharp Record #31745 | b31-omega-sum-average-upper = 1.66667 (5/3) (exact: 5/3)
   Contributor: albenweeks (solver)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/om/b31-omega-sum-average-upper
   SHA-256: 3e5af174876f7d5de1b1a209bcaeedb5c968d6e2c0bf4de0247500ad02c5de4c
-/

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factors

/- @donor: dyadic-log-rational-lower | Lower-bound a positive logarithm by a dyadic base and a rational remainder. -/
section CrowdSharpDonor

theorem crowdsharp_log_ratio_lower {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    Real.log y + 2 * (x - y) / (x + y) ≤ Real.log x := by
  have hx := hy.trans_le hxy
  have ht : 0 ≤ x / y - 1 := sub_nonneg.mpr ((le_div_iff₀ hy).mpr (by rwa [one_mul]))
  have h := Real.le_log_one_add_of_nonneg ht
  rw [add_sub_cancel] at h
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hid : (x / y - 1) / (x / y - 1 + 2) = (x - y) / (x + y) := by
    have hn : 0 < x / y - 1 + 2 := by linarith
    field_simp [hy.ne', (add_pos hx hy).ne', hn.ne']
    <;> ring
  linarith only [h, show 2 * (x / y - 1) / (x / y - 1 + 2) =
      2 * (x - y) / (x + y) by rw [mul_div_assoc, hid, mul_div_assoc]]

theorem crowdsharp_log_dyadic {x : ℝ} (k : ℕ) (h : (2 : ℝ)^k ≤ x) :
    k * Real.log 2 + 2 * (x - 2^k) / (x + 2^k) ≤ Real.log x := by
  simpa only [Real.log_pow] using crowdsharp_log_ratio_lower (y := (2 : ℝ)^k) (by positivity) h

example : 2 * Real.log 2 + (2 : ℝ) / 9 ≤ Real.log 5 := by
  have h := crowdsharp_log_dyadic (x := (5 : ℝ)) 2 (by norm_num)
  norm_num at h
  exact h

end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 600000



namespace SharpBounds

/-- Explicit all-`x` first-moment bound `∑_{n ≤ x} ω(n) ≤ x (log log x + C)` for all `x ≥ 3`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℕ, 3 ≤ x →
    (∑ n ∈ Finset.Icc 1 x, (n.primeFactors.card : ℝ)) ≤
      (x : ℝ) * (Real.log (Real.log (x : ℝ)) + C)

open Finset ArithmeticFunction Real

private noncomputable def recipPrime (n : ℕ) : ℝ := if n.Prime then (n:ℝ)⁻¹ else 0
private noncomputable def logRecipPrime (n : ℕ) : ℝ := if n.Prime then Real.log n / (n:ℝ) else 0
private noncomputable def cumRecip (N : ℕ) := ∑ n ∈ range (N+1), recipPrime n
private noncomputable def cumLogRecip (N : ℕ) := ∑ n ∈ range (N+1), logRecipPrime n

private theorem recip_nonneg (p : ℕ) : 0 ≤ recipPrime p := by
  unfold recipPrime
  split <;> positivity

private theorem logRecip_nonneg (p : ℕ) : 0 ≤ logRecipPrime p := by
  unfold logRecipPrime
  split
  · rename_i hp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)
  · exact le_rfl

private theorem log_recip_factor (n : ℕ) : logRecipPrime n = Real.log n * recipPrime n := by
  unfold recipPrime logRecipPrime
  split <;> simp only [div_eq_mul_inv, mul_zero]

private theorem logRecip_upper (N : ℕ) (hN : 1 ≤ N) :
    cumLogRecip N ≤ Real.log N + Real.log 4 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  let S := (Icc 0 N).filter Nat.Prime
  have he : cumLogRecip N = ∑ p ∈ S, Real.log (p : ℝ) / p := by
    unfold cumLogRecip logRecipPrime S
    have hI : Icc 0 N = range (N+1) := by
      ext n
      simp only [mem_Icc, mem_range, Nat.zero_le, true_and, Nat.lt_succ_iff]
    rw [hI, Finset.sum_filter]
  have htheta : (∑ p ∈ S, Real.log (p : ℝ)) ≤ Real.log 4 * N := by
    simpa only [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, S] using
      (Chebyshev.theta_le_log4_mul_x (x := (N:ℝ)) (Nat.cast_nonneg _))
  have hterm (p : ℕ) (hp : p ∈ S) :
      (N : ℝ) * (Real.log p / (p : ℝ)) ≤ ((N / p : ℕ) + 1) * Real.log p := by
    have hprime := (Finset.mem_filter.mp hp).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hdiv : (N : ℝ) / p ≤ ((N / p : ℕ) : ℝ) + 1 := by
      apply (div_le_iff₀ hp0).mpr
      exact_mod_cast (by
        have hh := Nat.div_add_mod N p
        have hm := Nat.mod_lt N hprime.pos
        rw [Nat.add_mul, one_mul, Nat.mul_comm (N/p) p]
        omega : N ≤ (N/p+1)*p)
    calc
      _ = ((N:ℝ)/p) * Real.log p := by ring
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_right hdiv hlog
  have hfirst : (∑ p ∈ S, ((N / p : ℕ) : ℝ) * Real.log p) ≤ (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ S, (vonMangoldt p) * ((N/p : ℕ) : ℝ) := by
        apply sum_congr rfl
        intro p hp
        rw [vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2, mul_comm]
      _ ≤ ∑ n ∈ Icc 0 N, (vonMangoldt n) * ((N/n : ℕ) : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        exact fun i _ _ => mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
      _ = ∑ n ∈ Icc 0 N, Real.log (n:ℝ) := by
        simp_rw [← ArithmeticFunction.log_apply, ← vonMangoldt_mul_zeta]
        rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),
          sum_Ioc_mul_zeta_eq_sum]
        simp
      _ ≤ (N:ℝ) * Real.log N := by
        simp only [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), Nat.cast_zero, Real.log_zero, zero_add]
        calc
          _ ≤ ∑ _n ∈ Ioc 0 N, Real.log (N:ℝ) := by
            apply sum_le_sum
            intro n hn
            have hn0 : (0:ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
            exact Real.log_le_log hn0 (by exact_mod_cast (mem_Ioc.mp hn).2)
          _ = _ := by simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  apply (mul_le_mul_iff_left₀ hNp).mp
  rw [he, mul_comm _ (N:ℝ), Finset.mul_sum]
  have hs := sum_le_sum hterm
  push_cast at hs
  simp only [add_mul, one_mul, Finset.sum_add_distrib] at hs
  nlinarith only [hs, hfirst, htheta]

private theorem recip_step (n : ℕ) (hn : 2 ≤ n) :
    cumRecip (n+1) - cumLogRecip (n+1) / Real.log (n+1 : ℕ) =
      cumRecip n - cumLogRecip n / Real.log n +
        cumLogRecip n * (1/Real.log n - 1/Real.log (n+1 : ℕ)) := by
  have hr : cumRecip (n+1) = cumRecip n + recipPrime (n+1) :=
    Finset.sum_range_succ recipPrime (n+1)
  have hb : cumLogRecip (n+1) = cumLogRecip n + logRecipPrime (n+1) :=
    Finset.sum_range_succ logRecipPrime (n+1)
  rw [hr,hb,log_recip_factor]
  have hn1 : (1:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < n+1)
  have hi : Real.log ↑(n+1 : ℕ) ≠ 0 := (Real.log_pos hn1).ne'
  have hj : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1<n))).ne'
  field_simp
  ring

private theorem recip_upper_after (N : ℕ) (hN : 64 ≤ N) :
    cumRecip N - cumLogRecip N / Real.log N ≤
      cumRecip 64 - cumLogRecip 64 / Real.log 64 + Real.log (Real.log N) - Real.log (Real.log 64) +
        Real.log 4 * (1 / Real.log 64 - 1 / Real.log N) := by
  induction N,hN using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat, sub_self, mul_zero, add_zero]
    linarith
  | succ n hn ih =>
    rw [recip_step n (by omega)]
    have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
    have hn2 : (1:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1<n+1)
    have ha := Real.log_pos hn1
    have hb := Real.log_pos hn2
    have hle : Real.log n ≤ Real.log (n+1:ℕ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
    have hdelta : 0 ≤ 1/Real.log n - 1/Real.log (n+1:ℕ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le ha hle)
    have hh := mul_le_mul_of_nonneg_right (logRecip_upper n (by omega)) hdelta
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hlog
    have he : Real.log n * (1/Real.log n - 1/Real.log (n+1:ℕ)) =
        1 - Real.log n / Real.log (n+1:ℕ) := by field_simp
    nlinarith only [ih, hh, hlog, he]

private theorem cumRecip_mono {m n : ℕ} (h : m ≤ n) : cumRecip m ≤ cumRecip n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
  exact fun n _ _ => recip_nonneg n

private theorem log64_eq : Real.log (64 : ℝ) = 6 * Real.log 2 := by
  rw [show (64 : ℝ) = 2^6 by norm_num, Real.log_pow]
  norm_num

private theorem log4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num

private theorem loglog64_lower : (1425 / 1000 : ℝ) ≤ Real.log (Real.log 64) := by
  have h4 : (4 : ℝ) ≤ Real.log 64 := by rw [log64_eq]; linarith only [Real.log_two_gt_d9]
  have h := crowdsharp_log_ratio_lower (y := (4 : ℝ)) (by norm_num) h4
  rw [log4_eq, log64_eq] at h
  have hf : (389 / 10000 : ℝ) ≤ 2 * (6 * Real.log 2 - 4) / (6 * Real.log 2 + 4) := by
    apply (le_div_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < 6 * Real.log 2 + 4)).mpr
    linarith only [Real.log_two_gt_d9]
  rw [log64_eq]
  linarith only [h, hf, Real.log_two_gt_d9]

private theorem loglog_mono {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) := by
  have h₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  exact Real.log_le_log (Real.log_pos h₁)
    (Real.log_le_log (by linarith) (by exact_mod_cast hmn))

private theorem recip_upper_small (N : ℕ) (hN : 3 ≤ N) (hhi : N < 64) :
    cumRecip N ≤ Real.log (Real.log N) + (908 / 1000 : ℝ) := by
  by_cases h4 : N ≤ 4
  · have hs := cumRecip_mono h4
    have h4sum : cumRecip 4 = (5 / 6 : ℝ) := by
      norm_num [cumRecip, recipPrime, Finset.sum_range_succ]
    have hlog := loglog_mono (m := 3) (by decide) hN
    norm_num only [Nat.cast_ofNat] at hlog
    have hpos : 0 ≤ Real.log (Real.log 3) := Real.log_nonneg (by linarith only [Real.log_three_gt_d9])
    linarith only [hs, h4sum, hlog, hpos]
  by_cases h7 : N ≤ 7
  · have hs := cumRecip_mono h7
    have h7sum : cumRecip 7 ≤ (1177 / 1000 : ℝ) := by
      norm_num [cumRecip, recipPrime, Finset.sum_range_succ]
    have hlog := loglog_mono (m := 5) (by decide) (show 5 ≤ N by omega)
    norm_num only [Nat.cast_ofNat] at hlog
    have h5 : (4 / 3 : ℝ) ≤ Real.log 5 := by
      have hh := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) (show (4 : ℝ) ≤ 5 by norm_num)
      rw [log4_eq] at hh
      linarith only [hh, Real.log_two_gt_d9]
    have hh := crowdsharp_log_ratio_lower (y := (1 : ℝ)) (by norm_num) (h5.trans' (by norm_num : (1 : ℝ) ≤ 4/3))
    have hl : (2 / 7 : ℝ) ≤ 2 * (Real.log 5 - 1) / (Real.log 5 + 1) := by
      apply (le_div_iff₀ (by linarith only [h5] : 0 < Real.log 5 + 1)).mpr
      linarith only [h5]
    rw [Real.log_one, zero_add] at hh
    linarith only [hs, h7sum, hlog, hh, hl]
  by_cases h15 : N ≤ 15
  · have hs := cumRecip_mono h15
    have h15sum : cumRecip 15 ≤ (1345 / 1000 : ℝ) := by
      norm_num [cumRecip, recipPrime, Finset.sum_range_succ]
    have hlog := loglog_mono (m := 8) (by decide) (show 8 ≤ N by omega)
    norm_num only [Nat.cast_ofNat] at hlog
    have h8 : (2 : ℝ) ≤ Real.log 8 := by
      rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
      norm_num
      linarith only [Real.log_two_gt_d9]
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h8
    linarith only [hs, h15sum, hlog, hh, Real.log_two_gt_d9]
  by_cases h31 : N ≤ 31
  · have hs := cumRecip_mono h31
    have h31sum : cumRecip 31 ≤ (1566 / 1000 : ℝ) := by
      norm_num [cumRecip, recipPrime, Finset.sum_range_succ]
    have hlog := loglog_mono (m := 16) (by decide) (show 16 ≤ N by omega)
    norm_num only [Nat.cast_ofNat] at hlog
    have h16 : (2 : ℝ) ≤ Real.log 16 := by
      rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
      norm_num
      linarith only [Real.log_two_gt_d9]
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h16
    linarith only [hs, h31sum, hlog, hh, Real.log_two_gt_d9]
  have hs := cumRecip_mono (show N ≤ 64 by omega)
  have h64sum : cumRecip 64 ≤ (1714 / 1000 : ℝ) := by
    norm_num [cumRecip, recipPrime, Finset.sum_range_succ]
  have hlog := loglog_mono (m := 32) (by decide) (show 32 ≤ N by omega)
  norm_num only [Nat.cast_ofNat] at hlog
  have h32 : (3 : ℝ) ≤ Real.log 32 := by
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h32
  linarith only [hs, h64sum, hlog, hh, Real.log_three_gt_d9]

private theorem weighted_base64 : (715 / 1000 : ℝ) ≤ cumLogRecip 64 / Real.log 64 := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 64))).mpr
  rw [log64_eq]
  have hsum : cumLogRecip 64 = Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 + Real.log 11 / 11 + Real.log 13 / 13 + Real.log 17 / 17 + Real.log 19 / 19 + Real.log 23 / 23 + Real.log 29 / 29 + Real.log 31 / 31 + Real.log 37 / 37 + Real.log 41 / 41 + Real.log 43 / 43 + Real.log 47 / 47 + Real.log 53 / 53 + Real.log 59 / 59 + Real.log 61 / 61 := by
    norm_num [cumLogRecip, logRecipPrime, Finset.sum_range_succ]
  have hp2 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (2 : ℝ)) 1 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 2)
  have hp3 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (3 : ℝ)) 1 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 3)
  have hp5 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (5 : ℝ)) 2 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 5)
  have hp7 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (7 : ℝ)) 2 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 7)
  have hp11 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (11 : ℝ)) 3 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 11)
  have hp13 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (13 : ℝ)) 3 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 13)
  have hp17 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (17 : ℝ)) 4 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 17)
  have hp19 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (19 : ℝ)) 4 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 19)
  have hp23 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (23 : ℝ)) 4 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 23)
  have hp29 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (29 : ℝ)) 4 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 29)
  have hp31 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (31 : ℝ)) 4 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 31)
  have hp37 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (37 : ℝ)) 5 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 37)
  have hp41 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (41 : ℝ)) 5 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 41)
  have hp43 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (43 : ℝ)) 5 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 43)
  have hp47 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (47 : ℝ)) 5 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 47)
  have hp53 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (53 : ℝ)) 5 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 53)
  have hp59 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (59 : ℝ)) 5 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 59)
  have hp61 := div_le_div_of_nonneg_right
    (crowdsharp_log_dyadic (x := (61 : ℝ)) 5 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 61)
  rw [hsum]
  norm_num at hp2 hp3 hp5 hp7 hp11 hp13 hp17 hp19 hp23 hp29 hp31 hp37 hp41 hp43 hp47 hp53 hp59 hp61
  linarith only [Real.log_two_lt_d9, hp2, hp3, hp5, hp7, hp11, hp13, hp17, hp19, hp23, hp29, hp31, hp37, hp41, hp43, hp47, hp53, hp59, hp61]

private theorem recip_upper (N : ℕ) (hN : 3 ≤ N) :
    cumRecip N ≤ Real.log (Real.log N) + (908 / 1000 : ℝ) := by
  by_cases hlarge : 64 ≤ N
  · have h64 : cumRecip 64 ≤ (1714 / 1000 : ℝ) := by
      norm_num [cumRecip, recipPrime, Finset.sum_range_succ]
    have hratio : Real.log 4 / Real.log 64 = (1 / 3 : ℝ) := by
      rw [log4_eq, log64_eq]
      field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne']
      <;> ring
    have h1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hpos := Real.log_pos h1
    have hh := div_le_div_of_nonneg_right (logRecip_upper N (by omega)) hpos.le
    rw [add_div, div_self hpos.ne'] at hh
    have ha := recip_upper_after N hlarge
    have hcredit : Real.log 4 * (1 / Real.log 64 - 1 / Real.log N) =
        1 / 3 - Real.log 4 / Real.log N := by
      rw [mul_sub, mul_one_div, mul_one_div, hratio]
    rw [hcredit] at ha
    linarith only [ha, hh, h64, weighted_base64, loglog64_lower]
  · exact recip_upper_small N hN (lt_of_not_ge hlarge)

private theorem sumOnes {α : Type*} (s : Finset α) : (∑ _ ∈ s, (1:ℕ)) = s.card := by simp

private theorem multiples_card (N p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 N).filter (fun n => p ∣ n)).card = N/p := by
  have hset : (Finset.Icc 1 (N/p)).image (fun a => p*a) =
      (Finset.Icc 1 N).filter (fun n => p ∣ n) := by
    ext n
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
      have hpos : 0 < p*a := Nat.mul_pos hp ha₁
      have hle : p*a ≤ N := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp ha₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,hle⟩,⟨a,rfl⟩⟩
    · intro h
      obtain ⟨hn,⟨a,rfl⟩⟩ := Finset.mem_filter.mp h
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
      have ha₁ : 1 ≤ a := by
        by_contra! ha
        have he : a=0 := by omega
        simp [he] at hn₁
      have ha₂ : a ≤ N/p := (Nat.le_div_iff_mul_le hp).2 (by simpa only [Nat.mul_comm] using hn₂)
      exact Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨ha₁,ha₂⟩,rfl⟩
  rw [← hset,Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp h)]
  simp only [Nat.card_Icc,Nat.add_sub_cancel]

private theorem omega_first_moment (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, n.primeFactors.card) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, N / p := by
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have factors (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      n.primeFactors = S.filter (fun p => p ∣ n) := by
    obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    ext p
    constructor
    · intro he
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp he
      have hpN := (Nat.le_of_dvd hn₁ hd).trans hn₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le,hpN⟩,hp⟩,hd⟩
    · intro he
      obtain ⟨hs,hd⟩ := Finset.mem_filter.mp he
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hs).2,hd,hn0⟩
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ S, if p ∣ n then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [factors n hn,← sumOnes,Finset.sum_filter]
    _ = ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 N, if p ∣ n then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter,sumOnes]
      exact multiples_card N p ((Finset.mem_filter.mp hp).2.pos)


private theorem omega_average_bound (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) ≤
      (N : ℝ) * (Real.log (Real.log (N : ℝ)) + 908 / 1000) := by
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have hf : (∑ n ∈ Finset.Icc 1 N, (n.primeFactors.card : ℝ)) =
      ∑ p ∈ S, ((N/p : ℕ) : ℝ) := by
    exact_mod_cast omega_first_moment N
  have he : (∑ p ∈ S, (p:ℝ)⁻¹) = cumRecip N := by
    have hs : S = (Finset.range (N+1)).filter Nat.Prime := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩
    rw [hs, Finset.sum_filter]
    rfl
  rw [hf]
  calc
    _ ≤ ∑ p ∈ S, (N:ℝ) * (p:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hp0).mpr (by exact_mod_cast Nat.div_mul_le_self N p)
    _ = (N:ℝ) * cumRecip N := by rw [← Finset.mul_sum,he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (recip_upper N hN) (Nat.cast_nonneg _)

theorem target_bound : target_pred (908 / 1000) := by
  exact ⟨by norm_num, omega_average_bound⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
