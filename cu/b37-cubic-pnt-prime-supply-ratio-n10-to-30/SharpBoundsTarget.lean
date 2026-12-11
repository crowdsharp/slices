/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b37-cubic-pnt-prime-supply-ratio-n10-to-30/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Normalized Cubic-Interval Prime Supply min_{10≤n≤30} #{n³<p<(n+1)³} · log((n+1)³) / (3n²+3n+1) ≥ C (`min_{10 <= n <= 30} |{n^3 < p < (n+1)^3 prime}| * log((n+1)^3) / (3n^2 + 3n + 1) >= C  (0.951602... at n = 12)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 10 ≤ n ∧ n ≤ 30 → C * ((3 * n ^ 2 + 3 * n + 1 : ℕ) : ℝ) ≤ ((((Finset.Icc (n ^ 3 + 1) ((n + 1) ^ 3 - 1)).filter Nat.Prime).card : ℕ) : ℝ) * Real.log (((n + 1) ^ 3 : ℕ) : ℝ)

private def trialFree (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => if n % d = 0 then false else trialFree n (d + 1) k

private theorem trialFree_spec {n k start d : ℕ} (h : trialFree n start k = true)
    (hd : start ≤ d) (hk : d < start + k) : ¬ d ∣ n := by
  induction k generalizing start with
  | zero => omega
  | succ k ih =>
    by_cases hmod : n % start = 0
    · simp [trialFree, hmod] at h
    · have ht : trialFree n (start + 1) k = true := by simpa [trialFree, hmod] using h
      by_cases heq : d = start
      · exact fun hdvd => hmod (Nat.dvd_iff_mod_eq_zero.mp (heq ▸ hdvd))
      · exact ih ht (by omega) (by omega)

private theorem trialPrime {n : ℕ} (hn : 2 ≤ n) (hu : n < 174 ^ 2)
    (h : trialFree n 2 172 = true) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, fun d hd hds => trialFree_spec h hd ?_⟩
  have hs : Nat.sqrt n < 174 := Nat.sqrt_lt.mpr (by simpa [pow_two] using hu)
  omega

private def primeCountTrial (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => primeCountTrial lo len + if trialFree (lo + len) 2 172 then 1 else 0

private theorem primeCountTrial_add (lo a b : ℕ) :
    primeCountTrial lo (a + b) = primeCountTrial lo a + primeCountTrial (lo + a) b := by
  induction b with
  | zero => simp [primeCountTrial]
  | succ b ih =>
    change primeCountTrial lo (a + b + 1) = _
    rw [primeCountTrial, ih, primeCountTrial, Nat.add_assoc lo a b, Nat.add_assoc]

private theorem primeCountTrial_le (lo len : ℕ) (hl : 2 ≤ lo) (hu : lo + len ≤ 174 ^ 2) :
    primeCountTrial lo len ≤ ((Finset.Ico lo (lo + len)).filter Nat.Prime).card := by
  induction len with
  | zero => simp [primeCountTrial]
  | succ len ih =>
    have hold := ih (by omega)
    have hlt : lo + len < 174 ^ 2 := by omega
    have hnmem : lo + len ∉ Finset.Ico lo (lo + len) := by simp
    rw [show lo + (len + 1) = (lo + len).succ by omega,
      Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right _ _), Finset.filter_insert]
    by_cases h : trialFree (lo + len) 2 172 = true
    · have hprime := trialPrime (by omega) hlt h
      simp only [primeCountTrial, h, ite_true, hprime]
      rw [Finset.card_insert_of_notMem (fun hm => hnmem (Finset.mem_filter.mp hm).1)]
      exact Nat.add_le_add_right hold _
    · simp only [primeCountTrial, if_neg h, add_zero]
      by_cases hprime : (lo + len).Prime
      · rw [if_pos hprime, Finset.card_insert_of_notMem (fun hm => hnmem (Finset.mem_filter.mp hm).1)]
        omega
      · simpa [hprime] using hold

private theorem log_lower_of_exp_bound {t B x : ℝ} (hx : 0 < x)
    (hs : 0 ≤ t / 16) (hu : t / 16 ≤ 1)
    (hexp : (∑ j ∈ Finset.range 14, (t / 16) ^ j / j.factorial) +
      (t / 16) ^ 14 * (14 + 1) / ((14 : ℕ).factorial * 14 : ℝ) ≤ B)
    (hpow : B ^ 16 ≤ x) : t ≤ Real.log x := by
  apply (Real.le_log_iff_exp_le hx).2
  have ht := (Real.exp_bound' hs hu (n := 14) (by norm_num)).trans hexp
  rw [show t = (16 : ℕ) * (t / 16) by push_cast; ring, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) ht _).trans hpow

private theorem countCase (n k : ℕ) (hn : 10 ≤ n) (hN : n ≤ 30)
    (hc : primeCountTrial (n ^ 3 + 1) ((n + 1) ^ 3 - (n ^ 3 + 1)) = k)
    (hlog : (95160168 / 100000000 : ℝ) * (3 * n ^ 2 + 3 * n + 1 : ℕ) / k ≤
      Real.log (((n + 1) ^ 3 : ℕ) : ℝ)) (hk : 0 < k) :
    (95160168 / 100000000 : ℝ) * (3 * n ^ 2 + 3 * n + 1 : ℕ) ≤
      (((Finset.Icc (n ^ 3 + 1) ((n + 1) ^ 3 - 1)).filter Nat.Prime).card : ℝ) *
        Real.log (((n + 1) ^ 3 : ℕ) : ℝ) := by
  have hlt : n ^ 3 < (n + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hub : (n + 1) ^ 3 ≤ (31 : ℕ) ^ 3 := Nat.pow_le_pow_left (by omega) _
  have hcount := primeCountTrial_le (n ^ 3 + 1) ((n + 1) ^ 3 - (n ^ 3 + 1))
    (by have := Nat.one_le_pow 3 n (by omega); omega) (by omega)
  rw [hc, Nat.add_sub_of_le (by omega)] at hcount
  have hI : Finset.Ico (n ^ 3 + 1) ((n + 1) ^ 3) =
      Finset.Icc (n ^ 3 + 1) ((n + 1) ^ 3 - 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hI] at hcount
  have hpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx : (1 : ℝ) ≤ (((n + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (n + 1) ^ 3 by omega)
  exact ((div_le_iff₀ hpos).mp hlog).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (Real.log_nonneg hx)) |>.trans_eq (mul_comm _ _)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_10 : primeCountTrial 1001 330 = 49 := by
  have part_1 : primeCountTrial 1193 138 = 22 := by rfl
  have total_1 : primeCountTrial 1193 138 = 22 :=
    part_1
  have part_0 : primeCountTrial 1001 192 = 27 := by rfl
  have total_0 : primeCountTrial 1001 330 = 49 :=
    by
      have split := primeCountTrial_add 1001 192 138
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_11 : primeCountTrial 1332 396 = 52 := by
  have part_2 : primeCountTrial 1716 12 = 2 := by rfl
  have total_2 : primeCountTrial 1716 12 = 2 :=
    part_2
  have part_1 : primeCountTrial 1524 192 = 26 := by rfl
  have total_1 : primeCountTrial 1524 204 = 28 :=
    by
      have split := primeCountTrial_add 1524 192 12
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 1332 192 = 24 := by rfl
  have total_0 : primeCountTrial 1332 396 = 52 :=
    by
      have split := primeCountTrial_add 1332 192 204
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_12 : primeCountTrial 1729 468 = 58 := by
  have part_2 : primeCountTrial 2113 84 = 9 := by rfl
  have total_2 : primeCountTrial 2113 84 = 9 :=
    part_2
  have part_1 : primeCountTrial 1921 192 = 25 := by rfl
  have total_1 : primeCountTrial 1921 276 = 34 :=
    by
      have split := primeCountTrial_add 1921 192 84
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 1729 192 = 24 := by rfl
  have total_0 : primeCountTrial 1729 468 = 58 :=
    by
      have split := primeCountTrial_add 1729 192 276
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_13 : primeCountTrial 2198 546 = 73 := by
  have part_2 : primeCountTrial 2582 162 = 24 := by rfl
  have total_2 : primeCountTrial 2582 162 = 24 :=
    part_2
  have part_1 : primeCountTrial 2390 192 = 21 := by rfl
  have total_1 : primeCountTrial 2390 354 = 45 :=
    by
      have split := primeCountTrial_add 2390 192 162
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 2198 192 = 28 := by rfl
  have total_0 : primeCountTrial 2198 546 = 73 :=
    by
      have split := primeCountTrial_add 2198 192 354
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_14 : primeCountTrial 2745 630 = 76 := by
  have part_3 : primeCountTrial 3321 54 = 9 := by rfl
  have total_3 : primeCountTrial 3321 54 = 9 :=
    part_3
  have part_2 : primeCountTrial 3129 192 = 22 := by rfl
  have total_2 : primeCountTrial 3129 246 = 31 :=
    by
      have split := primeCountTrial_add 3129 192 54
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 2937 192 = 22 := by rfl
  have total_1 : primeCountTrial 2937 438 = 53 :=
    by
      have split := primeCountTrial_add 2937 192 246
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 2745 192 = 23 := by rfl
  have total_0 : primeCountTrial 2745 630 = 76 :=
    by
      have split := primeCountTrial_add 2745 192 438
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_15 : primeCountTrial 3376 720 = 88 := by
  have part_3 : primeCountTrial 3952 144 = 16 := by rfl
  have total_3 : primeCountTrial 3952 144 = 16 :=
    part_3
  have part_2 : primeCountTrial 3760 192 = 26 := by rfl
  have total_2 : primeCountTrial 3760 336 = 42 :=
    by
      have split := primeCountTrial_add 3760 192 144
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 3568 192 = 23 := by rfl
  have total_1 : primeCountTrial 3568 528 = 65 :=
    by
      have split := primeCountTrial_add 3568 192 336
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 3376 192 = 23 := by rfl
  have total_0 : primeCountTrial 3376 720 = 88 :=
    by
      have split := primeCountTrial_add 3376 192 528
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_16 : primeCountTrial 4097 816 = 92 := by
  have part_4 : primeCountTrial 4865 48 = 5 := by rfl
  have total_4 : primeCountTrial 4865 48 = 5 :=
    part_4
  have part_3 : primeCountTrial 4673 192 = 20 := by rfl
  have total_3 : primeCountTrial 4673 240 = 25 :=
    by
      have split := primeCountTrial_add 4673 192 48
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 4481 192 = 24 := by rfl
  have total_2 : primeCountTrial 4481 432 = 49 :=
    by
      have split := primeCountTrial_add 4481 192 240
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 4289 192 = 19 := by rfl
  have total_1 : primeCountTrial 4289 624 = 68 :=
    by
      have split := primeCountTrial_add 4289 192 432
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 4097 192 = 24 := by rfl
  have total_0 : primeCountTrial 4097 816 = 92 :=
    by
      have split := primeCountTrial_add 4097 192 624
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_17 : primeCountTrial 4914 918 = 109 := by
  have part_4 : primeCountTrial 5682 150 = 18 := by rfl
  have total_4 : primeCountTrial 5682 150 = 18 :=
    part_4
  have part_3 : primeCountTrial 5490 192 = 22 := by rfl
  have total_3 : primeCountTrial 5490 342 = 40 :=
    by
      have split := primeCountTrial_add 5490 192 150
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 5298 192 = 23 := by rfl
  have total_2 : primeCountTrial 5298 534 = 63 :=
    by
      have split := primeCountTrial_add 5298 192 342
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 5106 192 = 20 := by rfl
  have total_1 : primeCountTrial 5106 726 = 83 :=
    by
      have split := primeCountTrial_add 5106 192 534
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 4914 192 = 26 := by rfl
  have total_0 : primeCountTrial 4914 918 = 109 :=
    by
      have split := primeCountTrial_add 4914 192 726
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_18 : primeCountTrial 5833 1026 = 117 := by
  have part_5 : primeCountTrial 6793 66 = 8 := by rfl
  have total_5 : primeCountTrial 6793 66 = 8 :=
    part_5
  have part_4 : primeCountTrial 6601 192 = 21 := by rfl
  have total_4 : primeCountTrial 6601 258 = 29 :=
    by
      have split := primeCountTrial_add 6601 192 66
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 6409 192 = 19 := by rfl
  have total_3 : primeCountTrial 6409 450 = 48 :=
    by
      have split := primeCountTrial_add 6409 192 258
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 6217 192 = 26 := by rfl
  have total_2 : primeCountTrial 6217 642 = 74 :=
    by
      have split := primeCountTrial_add 6217 192 450
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 6025 192 = 23 := by rfl
  have total_1 : primeCountTrial 6025 834 = 97 :=
    by
      have split := primeCountTrial_add 6025 192 642
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 5833 192 = 20 := by rfl
  have total_0 : primeCountTrial 5833 1026 = 117 :=
    by
      have split := primeCountTrial_add 5833 192 834
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_19 : primeCountTrial 6860 1140 = 125 := by
  have part_5 : primeCountTrial 7820 180 = 19 := by rfl
  have total_5 : primeCountTrial 7820 180 = 19 :=
    part_5
  have part_4 : primeCountTrial 7628 192 = 20 := by rfl
  have total_4 : primeCountTrial 7628 372 = 39 :=
    by
      have split := primeCountTrial_add 7628 192 180
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 7436 192 = 26 := by rfl
  have total_3 : primeCountTrial 7436 564 = 65 :=
    by
      have split := primeCountTrial_add 7436 192 372
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 7244 192 = 16 := by rfl
  have total_2 : primeCountTrial 7244 756 = 81 :=
    by
      have split := primeCountTrial_add 7244 192 564
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 7052 192 = 20 := by rfl
  have total_1 : primeCountTrial 7052 948 = 101 :=
    by
      have split := primeCountTrial_add 7052 192 756
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 6860 192 = 24 := by rfl
  have total_0 : primeCountTrial 6860 1140 = 125 :=
    by
      have split := primeCountTrial_add 6860 192 948
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_20 : primeCountTrial 8001 1260 = 140 := by
  have part_6 : primeCountTrial 9153 108 = 13 := by rfl
  have total_6 : primeCountTrial 9153 108 = 13 :=
    part_6
  have part_5 : primeCountTrial 8961 192 = 21 := by rfl
  have total_5 : primeCountTrial 8961 300 = 34 :=
    by
      have split := primeCountTrial_add 8961 192 108
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 8769 192 = 20 := by rfl
  have total_4 : primeCountTrial 8769 492 = 54 :=
    by
      have split := primeCountTrial_add 8769 192 300
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 8577 192 = 25 := by rfl
  have total_3 : primeCountTrial 8577 684 = 79 :=
    by
      have split := primeCountTrial_add 8577 192 492
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 8385 192 = 19 := by rfl
  have total_2 : primeCountTrial 8385 876 = 98 :=
    by
      have split := primeCountTrial_add 8385 192 684
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 8193 192 = 21 := by rfl
  have total_1 : primeCountTrial 8193 1068 = 119 :=
    by
      have split := primeCountTrial_add 8193 192 876
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 8001 192 = 21 := by rfl
  have total_0 : primeCountTrial 8001 1260 = 140 :=
    by
      have split := primeCountTrial_add 8001 192 1068
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_21 : primeCountTrial 9262 1386 = 151 := by
  have part_7 : primeCountTrial 10606 42 = 5 := by rfl
  have total_7 : primeCountTrial 10606 42 = 5 :=
    part_7
  have part_6 : primeCountTrial 10414 192 = 19 := by rfl
  have total_6 : primeCountTrial 10414 234 = 24 :=
    by
      have split := primeCountTrial_add 10414 192 42
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 10222 192 = 21 := by rfl
  have total_5 : primeCountTrial 10222 426 = 45 :=
    by
      have split := primeCountTrial_add 10222 192 234
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 10030 192 = 22 := by rfl
  have total_4 : primeCountTrial 10030 618 = 67 :=
    by
      have split := primeCountTrial_add 10030 192 426
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 9838 192 = 18 := by rfl
  have total_3 : primeCountTrial 9838 810 = 85 :=
    by
      have split := primeCountTrial_add 9838 192 618
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 9646 192 = 22 := by rfl
  have total_2 : primeCountTrial 9646 1002 = 107 :=
    by
      have split := primeCountTrial_add 9646 192 810
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 9454 192 = 21 := by rfl
  have total_1 : primeCountTrial 9454 1194 = 128 :=
    by
      have split := primeCountTrial_add 9454 192 1002
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 9262 192 = 23 := by rfl
  have total_0 : primeCountTrial 9262 1386 = 151 :=
    by
      have split := primeCountTrial_add 9262 192 1194
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_22 : primeCountTrial 10649 1518 = 159 := by
  have part_7 : primeCountTrial 11993 174 = 19 := by rfl
  have total_7 : primeCountTrial 11993 174 = 19 :=
    part_7
  have part_6 : primeCountTrial 11801 192 = 25 := by rfl
  have total_6 : primeCountTrial 11801 366 = 44 :=
    by
      have split := primeCountTrial_add 11801 192 174
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 11609 192 = 17 := by rfl
  have total_5 : primeCountTrial 11609 558 = 61 :=
    by
      have split := primeCountTrial_add 11609 192 366
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 11417 192 = 19 := by rfl
  have total_4 : primeCountTrial 11417 750 = 80 :=
    by
      have split := primeCountTrial_add 11417 192 558
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 11225 192 = 20 := by rfl
  have total_3 : primeCountTrial 11225 942 = 100 :=
    by
      have split := primeCountTrial_add 11225 192 750
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 11033 192 = 20 := by rfl
  have total_2 : primeCountTrial 11033 1134 = 120 :=
    by
      have split := primeCountTrial_add 11033 192 942
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 10841 192 = 20 := by rfl
  have total_1 : primeCountTrial 10841 1326 = 140 :=
    by
      have split := primeCountTrial_add 10841 192 1134
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 10649 192 = 19 := by rfl
  have total_0 : primeCountTrial 10649 1518 = 159 :=
    by
      have split := primeCountTrial_add 10649 192 1326
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_23 : primeCountTrial 12168 1656 = 176 := by
  have part_8 : primeCountTrial 13704 120 = 13 := by rfl
  have total_8 : primeCountTrial 13704 120 = 13 :=
    part_8
  have part_7 : primeCountTrial 13512 192 = 20 := by rfl
  have total_7 : primeCountTrial 13512 312 = 33 :=
    by
      have split := primeCountTrial_add 13512 192 120
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_7 total_8)
  have part_6 : primeCountTrial 13320 192 = 19 := by rfl
  have total_6 : primeCountTrial 13320 504 = 52 :=
    by
      have split := primeCountTrial_add 13320 192 312
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 13128 192 = 19 := by rfl
  have total_5 : primeCountTrial 13128 696 = 71 :=
    by
      have split := primeCountTrial_add 13128 192 504
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 12936 192 = 22 := by rfl
  have total_4 : primeCountTrial 12936 888 = 93 :=
    by
      have split := primeCountTrial_add 12936 192 696
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 12744 192 = 19 := by rfl
  have total_3 : primeCountTrial 12744 1080 = 112 :=
    by
      have split := primeCountTrial_add 12744 192 888
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 12552 192 = 22 := by rfl
  have total_2 : primeCountTrial 12552 1272 = 134 :=
    by
      have split := primeCountTrial_add 12552 192 1080
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 12360 192 = 24 := by rfl
  have total_1 : primeCountTrial 12360 1464 = 158 :=
    by
      have split := primeCountTrial_add 12360 192 1272
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 12168 192 = 18 := by rfl
  have total_0 : primeCountTrial 12168 1656 = 176 :=
    by
      have split := primeCountTrial_add 12168 192 1464
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_24 : primeCountTrial 13825 1800 = 188 := by
  have part_9 : primeCountTrial 15553 72 = 7 := by rfl
  have total_9 : primeCountTrial 15553 72 = 7 :=
    part_9
  have part_8 : primeCountTrial 15361 192 = 20 := by rfl
  have total_8 : primeCountTrial 15361 264 = 27 :=
    by
      have split := primeCountTrial_add 15361 192 72
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_8 total_9)
  have part_7 : primeCountTrial 15169 192 = 23 := by rfl
  have total_7 : primeCountTrial 15169 456 = 50 :=
    by
      have split := primeCountTrial_add 15169 192 264
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_7 total_8)
  have part_6 : primeCountTrial 14977 192 = 18 := by rfl
  have total_6 : primeCountTrial 14977 648 = 68 :=
    by
      have split := primeCountTrial_add 14977 192 456
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 14785 192 = 20 := by rfl
  have total_5 : primeCountTrial 14785 840 = 88 :=
    by
      have split := primeCountTrial_add 14785 192 648
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 14593 192 = 24 := by rfl
  have total_4 : primeCountTrial 14593 1032 = 112 :=
    by
      have split := primeCountTrial_add 14593 192 840
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 14401 192 = 23 := by rfl
  have total_3 : primeCountTrial 14401 1224 = 135 :=
    by
      have split := primeCountTrial_add 14401 192 1032
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 14209 192 = 15 := by rfl
  have total_2 : primeCountTrial 14209 1416 = 150 :=
    by
      have split := primeCountTrial_add 14209 192 1224
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 14017 192 = 17 := by rfl
  have total_1 : primeCountTrial 14017 1608 = 167 :=
    by
      have split := primeCountTrial_add 14017 192 1416
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 13825 192 = 21 := by rfl
  have total_0 : primeCountTrial 13825 1800 = 188 :=
    by
      have split := primeCountTrial_add 13825 192 1608
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_25 : primeCountTrial 15626 1950 = 199 := by
  have part_10 : primeCountTrial 17546 30 = 3 := by rfl
  have total_10 : primeCountTrial 17546 30 = 3 :=
    part_10
  have part_9 : primeCountTrial 17354 192 = 22 := by rfl
  have total_9 : primeCountTrial 17354 222 = 25 :=
    by
      have split := primeCountTrial_add 17354 192 30
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_9 total_10)
  have part_8 : primeCountTrial 17162 192 = 19 := by rfl
  have total_8 : primeCountTrial 17162 414 = 44 :=
    by
      have split := primeCountTrial_add 17162 192 222
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_8 total_9)
  have part_7 : primeCountTrial 16970 192 = 20 := by rfl
  have total_7 : primeCountTrial 16970 606 = 64 :=
    by
      have split := primeCountTrial_add 16970 192 414
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_7 total_8)
  have part_6 : primeCountTrial 16778 192 = 18 := by rfl
  have total_6 : primeCountTrial 16778 798 = 82 :=
    by
      have split := primeCountTrial_add 16778 192 606
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 16586 192 = 19 := by rfl
  have total_5 : primeCountTrial 16586 990 = 101 :=
    by
      have split := primeCountTrial_add 16586 192 798
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 16394 192 = 19 := by rfl
  have total_4 : primeCountTrial 16394 1182 = 120 :=
    by
      have split := primeCountTrial_add 16394 192 990
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 16202 192 = 17 := by rfl
  have total_3 : primeCountTrial 16202 1374 = 137 :=
    by
      have split := primeCountTrial_add 16202 192 1182
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 16010 192 = 19 := by rfl
  have total_2 : primeCountTrial 16010 1566 = 156 :=
    by
      have split := primeCountTrial_add 16010 192 1374
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 15818 192 = 18 := by rfl
  have total_1 : primeCountTrial 15818 1758 = 174 :=
    by
      have split := primeCountTrial_add 15818 192 1566
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 15626 192 = 25 := by rfl
  have total_0 : primeCountTrial 15626 1950 = 199 :=
    by
      have split := primeCountTrial_add 15626 192 1758
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_26 : primeCountTrial 17577 2106 = 207 := by
  have part_10 : primeCountTrial 19497 186 = 15 := by rfl
  have total_10 : primeCountTrial 19497 186 = 15 :=
    part_10
  have part_9 : primeCountTrial 19305 192 = 24 := by rfl
  have total_9 : primeCountTrial 19305 378 = 39 :=
    by
      have split := primeCountTrial_add 19305 192 186
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_9 total_10)
  have part_8 : primeCountTrial 19113 192 = 19 := by rfl
  have total_8 : primeCountTrial 19113 570 = 58 :=
    by
      have split := primeCountTrial_add 19113 192 378
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_8 total_9)
  have part_7 : primeCountTrial 18921 192 = 15 := by rfl
  have total_7 : primeCountTrial 18921 762 = 73 :=
    by
      have split := primeCountTrial_add 18921 192 570
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_7 total_8)
  have part_6 : primeCountTrial 18729 192 = 17 := by rfl
  have total_6 : primeCountTrial 18729 954 = 90 :=
    by
      have split := primeCountTrial_add 18729 192 762
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 18537 192 = 15 := by rfl
  have total_5 : primeCountTrial 18537 1146 = 105 :=
    by
      have split := primeCountTrial_add 18537 192 954
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 18345 192 = 20 := by rfl
  have total_4 : primeCountTrial 18345 1338 = 125 :=
    by
      have split := primeCountTrial_add 18345 192 1146
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 18153 192 = 21 := by rfl
  have total_3 : primeCountTrial 18153 1530 = 146 :=
    by
      have split := primeCountTrial_add 18153 192 1338
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 17961 192 = 22 := by rfl
  have total_2 : primeCountTrial 17961 1722 = 168 :=
    by
      have split := primeCountTrial_add 17961 192 1530
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 17769 192 = 20 := by rfl
  have total_1 : primeCountTrial 17769 1914 = 188 :=
    by
      have split := primeCountTrial_add 17769 192 1722
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 17577 192 = 19 := by rfl
  have total_0 : primeCountTrial 17577 2106 = 207 :=
    by
      have split := primeCountTrial_add 17577 192 1914
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_27 : primeCountTrial 19684 2268 = 233 := by
  have part_11 : primeCountTrial 21796 156 = 16 := by rfl
  have total_11 : primeCountTrial 21796 156 = 16 :=
    part_11
  have part_10 : primeCountTrial 21604 192 = 18 := by rfl
  have total_10 : primeCountTrial 21604 348 = 34 :=
    by
      have split := primeCountTrial_add 21604 192 156
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_10 total_11)
  have part_9 : primeCountTrial 21412 192 = 22 := by rfl
  have total_9 : primeCountTrial 21412 540 = 56 :=
    by
      have split := primeCountTrial_add 21412 192 348
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_9 total_10)
  have part_8 : primeCountTrial 21220 192 = 19 := by rfl
  have total_8 : primeCountTrial 21220 732 = 75 :=
    by
      have split := primeCountTrial_add 21220 192 540
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_8 total_9)
  have part_7 : primeCountTrial 21028 192 = 19 := by rfl
  have total_7 : primeCountTrial 21028 924 = 94 :=
    by
      have split := primeCountTrial_add 21028 192 732
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_7 total_8)
  have part_6 : primeCountTrial 20836 192 = 22 := by rfl
  have total_6 : primeCountTrial 20836 1116 = 116 :=
    by
      have split := primeCountTrial_add 20836 192 924
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 20644 192 = 17 := by rfl
  have total_5 : primeCountTrial 20644 1308 = 133 :=
    by
      have split := primeCountTrial_add 20644 192 1116
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 20452 192 = 17 := by rfl
  have total_4 : primeCountTrial 20452 1500 = 150 :=
    by
      have split := primeCountTrial_add 20452 192 1308
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 20260 192 = 21 := by rfl
  have total_3 : primeCountTrial 20260 1692 = 171 :=
    by
      have split := primeCountTrial_add 20260 192 1500
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 20068 192 = 20 := by rfl
  have total_2 : primeCountTrial 20068 1884 = 191 :=
    by
      have split := primeCountTrial_add 20068 192 1692
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 19876 192 = 21 := by rfl
  have total_1 : primeCountTrial 19876 2076 = 212 :=
    by
      have split := primeCountTrial_add 19876 192 1884
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 19684 192 = 21 := by rfl
  have total_0 : primeCountTrial 19684 2268 = 233 :=
    by
      have split := primeCountTrial_add 19684 192 2076
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_28 : primeCountTrial 21953 2436 = 247 := by
  have part_12 : primeCountTrial 24257 132 = 8 := by rfl
  have total_12 : primeCountTrial 24257 132 = 8 :=
    part_12
  have part_11 : primeCountTrial 24065 192 = 23 := by rfl
  have total_11 : primeCountTrial 24065 324 = 31 :=
    by
      have split := primeCountTrial_add 24065 192 132
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_11 total_12)
  have part_10 : primeCountTrial 23873 192 = 22 := by rfl
  have total_10 : primeCountTrial 23873 516 = 53 :=
    by
      have split := primeCountTrial_add 23873 192 324
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_10 total_11)
  have part_9 : primeCountTrial 23681 192 = 19 := by rfl
  have total_9 : primeCountTrial 23681 708 = 72 :=
    by
      have split := primeCountTrial_add 23681 192 516
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_9 total_10)
  have part_8 : primeCountTrial 23489 192 = 23 := by rfl
  have total_8 : primeCountTrial 23489 900 = 95 :=
    by
      have split := primeCountTrial_add 23489 192 708
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_8 total_9)
  have part_7 : primeCountTrial 23297 192 = 15 := by rfl
  have total_7 : primeCountTrial 23297 1092 = 110 :=
    by
      have split := primeCountTrial_add 23297 192 900
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_7 total_8)
  have part_6 : primeCountTrial 23105 192 = 17 := by rfl
  have total_6 : primeCountTrial 23105 1284 = 127 :=
    by
      have split := primeCountTrial_add 23105 192 1092
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 22913 192 = 23 := by rfl
  have total_5 : primeCountTrial 22913 1476 = 150 :=
    by
      have split := primeCountTrial_add 22913 192 1284
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 22721 192 = 19 := by rfl
  have total_4 : primeCountTrial 22721 1668 = 169 :=
    by
      have split := primeCountTrial_add 22721 192 1476
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 22529 192 = 21 := by rfl
  have total_3 : primeCountTrial 22529 1860 = 190 :=
    by
      have split := primeCountTrial_add 22529 192 1668
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 22337 192 = 17 := by rfl
  have total_2 : primeCountTrial 22337 2052 = 207 :=
    by
      have split := primeCountTrial_add 22337 192 1860
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 22145 192 = 18 := by rfl
  have total_1 : primeCountTrial 22145 2244 = 225 :=
    by
      have split := primeCountTrial_add 22145 192 2052
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 21953 192 = 22 := by rfl
  have total_0 : primeCountTrial 21953 2436 = 247 :=
    by
      have split := primeCountTrial_add 21953 192 2244
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_29 : primeCountTrial 24390 2610 = 254 := by
  have part_13 : primeCountTrial 26886 114 = 12 := by rfl
  have total_13 : primeCountTrial 26886 114 = 12 :=
    part_13
  have part_12 : primeCountTrial 26694 192 = 22 := by rfl
  have total_12 : primeCountTrial 26694 306 = 34 :=
    by
      have split := primeCountTrial_add 26694 192 114
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_12 total_13)
  have part_11 : primeCountTrial 26502 192 = 16 := by rfl
  have total_11 : primeCountTrial 26502 498 = 50 :=
    by
      have split := primeCountTrial_add 26502 192 306
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_11 total_12)
  have part_10 : primeCountTrial 26310 192 = 20 := by rfl
  have total_10 : primeCountTrial 26310 690 = 70 :=
    by
      have split := primeCountTrial_add 26310 192 498
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_10 total_11)
  have part_9 : primeCountTrial 26118 192 = 20 := by rfl
  have total_9 : primeCountTrial 26118 882 = 90 :=
    by
      have split := primeCountTrial_add 26118 192 690
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_9 total_10)
  have part_8 : primeCountTrial 25926 192 = 20 := by rfl
  have total_8 : primeCountTrial 25926 1074 = 110 :=
    by
      have split := primeCountTrial_add 25926 192 882
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_8 total_9)
  have part_7 : primeCountTrial 25734 192 = 18 := by rfl
  have total_7 : primeCountTrial 25734 1266 = 128 :=
    by
      have split := primeCountTrial_add 25734 192 1074
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_7 total_8)
  have part_6 : primeCountTrial 25542 192 = 20 := by rfl
  have total_6 : primeCountTrial 25542 1458 = 148 :=
    by
      have split := primeCountTrial_add 25542 192 1266
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 25350 192 = 17 := by rfl
  have total_5 : primeCountTrial 25350 1650 = 165 :=
    by
      have split := primeCountTrial_add 25350 192 1458
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 25158 192 = 20 := by rfl
  have total_4 : primeCountTrial 25158 1842 = 185 :=
    by
      have split := primeCountTrial_add 25158 192 1650
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 24966 192 = 19 := by rfl
  have total_3 : primeCountTrial 24966 2034 = 204 :=
    by
      have split := primeCountTrial_add 24966 192 1842
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 24774 192 = 17 := by rfl
  have total_2 : primeCountTrial 24774 2226 = 221 :=
    by
      have split := primeCountTrial_add 24774 192 2034
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 24582 192 = 15 := by rfl
  have total_1 : primeCountTrial 24582 2418 = 236 :=
    by
      have split := primeCountTrial_add 24582 192 2226
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 24390 192 = 18 := by rfl
  have total_0 : primeCountTrial 24390 2610 = 254 :=
    by
      have split := primeCountTrial_add 24390 192 2418
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem count_30 : primeCountTrial 27001 2790 = 267 := by
  have part_14 : primeCountTrial 29689 102 = 7 := by rfl
  have total_14 : primeCountTrial 29689 102 = 7 :=
    part_14
  have part_13 : primeCountTrial 29497 192 = 18 := by rfl
  have total_13 : primeCountTrial 29497 294 = 25 :=
    by
      have split := primeCountTrial_add 29497 192 102
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_13 total_14)
  have part_12 : primeCountTrial 29305 192 = 19 := by rfl
  have total_12 : primeCountTrial 29305 486 = 44 :=
    by
      have split := primeCountTrial_add 29305 192 294
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_12 total_13)
  have part_11 : primeCountTrial 29113 192 = 21 := by rfl
  have total_11 : primeCountTrial 29113 678 = 65 :=
    by
      have split := primeCountTrial_add 29113 192 486
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_11 total_12)
  have part_10 : primeCountTrial 28921 192 = 16 := by rfl
  have total_10 : primeCountTrial 28921 870 = 81 :=
    by
      have split := primeCountTrial_add 28921 192 678
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_10 total_11)
  have part_9 : primeCountTrial 28729 192 = 18 := by rfl
  have total_9 : primeCountTrial 28729 1062 = 99 :=
    by
      have split := primeCountTrial_add 28729 192 870
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_9 total_10)
  have part_8 : primeCountTrial 28537 192 = 27 := by rfl
  have total_8 : primeCountTrial 28537 1254 = 126 :=
    by
      have split := primeCountTrial_add 28537 192 1062
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_8 total_9)
  have part_7 : primeCountTrial 28345 192 = 17 := by rfl
  have total_7 : primeCountTrial 28345 1446 = 143 :=
    by
      have split := primeCountTrial_add 28345 192 1254
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_7 total_8)
  have part_6 : primeCountTrial 28153 192 = 15 := by rfl
  have total_6 : primeCountTrial 28153 1638 = 158 :=
    by
      have split := primeCountTrial_add 28153 192 1446
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_6 total_7)
  have part_5 : primeCountTrial 27961 192 = 19 := by rfl
  have total_5 : primeCountTrial 27961 1830 = 177 :=
    by
      have split := primeCountTrial_add 27961 192 1638
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_5 total_6)
  have part_4 : primeCountTrial 27769 192 = 21 := by rfl
  have total_4 : primeCountTrial 27769 2022 = 198 :=
    by
      have split := primeCountTrial_add 27769 192 1830
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_4 total_5)
  have part_3 : primeCountTrial 27577 192 = 20 := by rfl
  have total_3 : primeCountTrial 27577 2214 = 218 :=
    by
      have split := primeCountTrial_add 27577 192 2022
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_3 total_4)
  have part_2 : primeCountTrial 27385 192 = 17 := by rfl
  have total_2 : primeCountTrial 27385 2406 = 235 :=
    by
      have split := primeCountTrial_add 27385 192 2214
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_2 total_3)
  have part_1 : primeCountTrial 27193 192 = 15 := by rfl
  have total_1 : primeCountTrial 27193 2598 = 250 :=
    by
      have split := primeCountTrial_add 27193 192 2406
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_1 total_2)
  have part_0 : primeCountTrial 27001 192 = 17 := by rfl
  have total_0 : primeCountTrial 27001 2790 = 267 :=
    by
      have split := primeCountTrial_add 27001 192 2598
      norm_num only [Nat.reduceAdd] at split
      exact split.trans (congrArg₂ Nat.add part_0 total_1)
  exact total_0

set_option maxHeartbeats 1200000 in
theorem target_bound : target_pred (95160168 / 100000000) := by
  rintro n ⟨hn, hN⟩
  interval_cases n
  · refine countCase 10 49 (by norm_num) (by norm_num) count_10 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 1494453223511843 / 1000000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 11 52 (by norm_num) (by norm_num) count_11 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 787353758574099 / 500000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 12 58 (by norm_num) (by norm_num) count_12 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 808787411077501 / 500000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 13 73 (by norm_num) (by norm_num) count_13 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 312302818840681 / 200000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 14 76 (by norm_num) (by norm_num) count_14 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 327706126663551 / 200000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 15 88 (by norm_num) (by norm_num) count_15 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 40697479988561 / 25000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 16 92 (by norm_num) (by norm_num) count_16 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 1695817272240913 / 1000000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 17 109 (by norm_num) (by norm_num) count_17 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 82555357984503 / 50000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 18 117 (by norm_num) (by norm_num) count_18 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 1685494942341259 / 1000000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 19 125 (by norm_num) (by norm_num) count_19 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 344194231673023 / 200000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 20 140 (by norm_num) (by norm_num) count_20 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 341729037056341 / 200000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 21 151 (by norm_num) (by norm_num) count_21 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 172685950066851 / 100000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 22 159 (by norm_num) (by norm_num) count_22 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 1765074650241553 / 1000000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 23 176 (by norm_num) (by norm_num) count_23 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 350115101921803 / 200000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 24 188 (by norm_num) (by norm_num) count_24 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 1767840688113491 / 1000000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 25 199 (by norm_num) (by norm_num) count_25 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 179157500654541 / 100000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 26 207 (by norm_num) (by norm_num) count_26 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 1831951635137921 / 1000000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 27 233 (by norm_num) (by norm_num) count_27 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 1784575040531067 / 1000000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 28 247 (by norm_num) (by norm_num) count_28 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 1798233840233409 / 1000000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 29 254 (by norm_num) (by norm_num) count_29 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 1842965540345893 / 1000000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine countCase 30 267 (by norm_num) (by norm_num) count_30 ?_ (by norm_num)
    norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    apply log_lower_of_exp_bound (B := 372419740932199 / 200000000000000) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
