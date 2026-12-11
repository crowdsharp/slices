/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FrontierAPoleR1868Bound (rTarget : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FrontierAPoleR1868Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fr/frontier-a-pole-r1868/ (exclude .lake/) -/

import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec: 4-prime Staircase-Bonferroni wheel pole index `r`
    (Frontier A v11: `r = 1,868`, up from `r = 1,398` in v7/v8):
    the reciprocal tail `∑_{4 ≤ i < r} 1 / p_i` stays strictly below the 4-prime Staircase-Bonferroni
    sifting ceiling `1.62` (which crosses near `r = 1,868`, impossible to cheese arbitrarily high). -/
def FrontierAPoleR1868Bound (rTarget : ℝ) : Prop :=
  ∃ r : ℕ, rTarget ≤ (r : ℝ) ∧
    (∑ i ∈ Finset.Ico 4 r, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) < (162 : ℝ) / 100

private def noDivisor (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => noDivisor n k &&
      (if (k + 2)^2 ≤ n then n % (k + 2) != 0 else true)

private theorem noDivisor_iff (n k : ℕ) : noDivisor n k = true ↔
    ∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → d^2 ≤ n → ¬ d ∣ n := by
  induction k with
  | zero =>
    simp only [noDivisor, true_iff]
    intro d hd hlo
    omega
  | succ k ih =>
    rw [noDivisor, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hn⟩ d hd hdk hsq
      by_cases e : d = k + 2
      · subst d
        simpa [hsq, Nat.dvd_iff_mod_eq_zero] using hn
      · exact h d hd (by omega) hsq
    · intro h
      constructor
      · exact fun d hd hu hs => h d hd (by omega) hs
      · by_cases hs : (k + 2)^2 ≤ n
        · simpa [hs, Nat.dvd_iff_mod_eq_zero] using
            h (k + 2) (by omega) (by omega) hs
        · simp [hs]

private def tablePrime (n : ℕ) : Bool := (2 ≤ n) && noDivisor n 88

private theorem tablePrime_iff (n : ℕ) (hn : n ≤ 8000) :
    tablePrime n = true ↔ Nat.Prime n := by
  simp only [tablePrime, Bool.and_eq_true, decide_eq_true_eq, noDivisor_iff]
  constructor
  · rintro ⟨hp, hd⟩
    by_contra hnp
    have hmin := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have h89 : n.minFac ≤ 89 := by
      by_contra! hh
      have := pow_le_pow_left' (show 90 ≤ n.minFac by omega) 2
      omega
    exact hd n.minFac hmin h89 hsq (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hd hdk hs hdvd
    have hlt : d < n := by
      nlinarith [Nat.mul_le_mul_left d (show 2 ≤ d by omega)]
    exact ((Nat.prime_def_lt'.mp hp).2 d hd hlt) hdvd

private def sumFrom (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumFrom f start n + f (start + n)

private theorem sumFrom_add (f : ℕ → ℕ) (start n m : ℕ) :
    sumFrom f start (n + m) =
      sumFrom f start n + sumFrom f (start + n) m := by
  induction m with
  | zero => simp [sumFrom]
  | succ m ih =>
    rw [Nat.add_succ, sumFrom, ih, sumFrom, Nat.add_assoc, Nat.add_assoc]

private theorem sumFrom_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    sumFrom f 0 n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFrom, Finset.sum_range_succ, ih, Nat.zero_add]

private def countFn (n : ℕ) : ℕ := if tablePrime n then 1 else 0
private def upperFn (n : ℕ) : ℕ :=
  if 11 ≤ n && tablePrime n then 1000000 / n + 1 else 0

set_option maxRecDepth 4096 in
private theorem countFn_100 : sumFrom countFn 0 100 = 25 := by
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_100 : sumFrom upperFn 0 100 = 626639 := by
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_200 : sumFrom countFn 0 200 = 46 := by
  rw [show (200 : ℕ) = 100 + 100 by rfl, sumFrom_add, countFn_100]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_200 : sumFrom upperFn 0 200 = 772867 := by
  rw [show (200 : ℕ) = 100 + 100 by rfl, sumFrom_add, upperFn_100]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_300 : sumFrom countFn 0 300 = 62 := by
  rw [show (300 : ℕ) = 200 + 100 by rfl, sumFrom_add, countFn_200]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_300 : sumFrom upperFn 0 300 = 836698 := by
  rw [show (300 : ℕ) = 200 + 100 by rfl, sumFrom_add, upperFn_200]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_400 : sumFrom countFn 0 400 = 78 := by
  rw [show (400 : ℕ) = 300 + 100 by rfl, sumFrom_add, countFn_300]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_400 : sumFrom upperFn 0 400 = 882625 := by
  rw [show (400 : ℕ) = 300 + 100 by rfl, sumFrom_add, upperFn_300]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_500 : sumFrom countFn 0 500 = 95 := by
  rw [show (500 : ℕ) = 400 + 100 by rfl, sumFrom_add, countFn_400]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_500 : sumFrom upperFn 0 500 = 920567 := by
  rw [show (500 : ℕ) = 400 + 100 by rfl, sumFrom_add, upperFn_400]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_600 : sumFrom countFn 0 600 = 109 := by
  rw [show (600 : ℕ) = 500 + 100 by rfl, sumFrom_add, countFn_500]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_600 : sumFrom upperFn 0 600 = 945910 := by
  rw [show (600 : ℕ) = 500 + 100 by rfl, sumFrom_add, upperFn_500]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_700 : sumFrom countFn 0 700 = 125 := by
  rw [show (700 : ℕ) = 600 + 100 by rfl, sumFrom_add, countFn_600]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_700 : sumFrom upperFn 0 700 = 970779 := by
  rw [show (700 : ℕ) = 600 + 100 by rfl, sumFrom_add, upperFn_600]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_800 : sumFrom countFn 0 800 = 139 := by
  rw [show (800 : ℕ) = 700 + 100 by rfl, sumFrom_add, countFn_700]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_800 : sumFrom upperFn 0 800 = 989539 := by
  rw [show (800 : ℕ) = 700 + 100 by rfl, sumFrom_add, upperFn_700]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_900 : sumFrom countFn 0 900 = 154 := by
  rw [show (900 : ℕ) = 800 + 100 by rfl, sumFrom_add, countFn_800]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_900 : sumFrom upperFn 0 900 = 1007256 := by
  rw [show (900 : ℕ) = 800 + 100 by rfl, sumFrom_add, upperFn_800]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1000 : sumFrom countFn 0 1000 = 168 := by
  rw [show (1000 : ℕ) = 900 + 100 by rfl, sumFrom_add, countFn_900]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1000 : sumFrom upperFn 0 1000 = 1021981 := by
  rw [show (1000 : ℕ) = 900 + 100 by rfl, sumFrom_add, upperFn_900]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1100 : sumFrom countFn 0 1100 = 184 := by
  rw [show (1100 : ℕ) = 1000 + 100 by rfl, sumFrom_add, countFn_1000]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1100 : sumFrom upperFn 0 1100 = 1037215 := by
  rw [show (1100 : ℕ) = 1000 + 100 by rfl, sumFrom_add, upperFn_1000]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1200 : sumFrom countFn 0 1200 = 196 := by
  rw [show (1200 : ℕ) = 1100 + 100 by rfl, sumFrom_add, countFn_1100]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1200 : sumFrom upperFn 0 1200 = 1047677 := by
  rw [show (1200 : ℕ) = 1100 + 100 by rfl, sumFrom_add, upperFn_1100]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1300 : sumFrom countFn 0 1300 = 211 := by
  rw [show (1300 : ℕ) = 1200 + 100 by rfl, sumFrom_add, countFn_1200]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1300 : sumFrom upperFn 0 1300 = 1059676 := by
  rw [show (1300 : ℕ) = 1200 + 100 by rfl, sumFrom_add, upperFn_1200]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1400 : sumFrom countFn 0 1400 = 222 := by
  rw [show (1400 : ℕ) = 1300 + 100 by rfl, sumFrom_add, countFn_1300]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1400 : sumFrom upperFn 0 1400 = 1067886 := by
  rw [show (1400 : ℕ) = 1300 + 100 by rfl, sumFrom_add, upperFn_1300]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1500 : sumFrom countFn 0 1500 = 239 := by
  rw [show (1500 : ℕ) = 1400 + 100 by rfl, sumFrom_add, countFn_1400]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1500 : sumFrom upperFn 0 1500 = 1079564 := by
  rw [show (1500 : ℕ) = 1400 + 100 by rfl, sumFrom_add, upperFn_1400]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1600 : sumFrom countFn 0 1600 = 251 := by
  rw [show (1600 : ℕ) = 1500 + 100 by rfl, sumFrom_add, countFn_1500]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1600 : sumFrom upperFn 0 1600 = 1087287 := by
  rw [show (1600 : ℕ) = 1500 + 100 by rfl, sumFrom_add, upperFn_1500]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1700 : sumFrom countFn 0 1700 = 266 := by
  rw [show (1700 : ℕ) = 1600 + 100 by rfl, sumFrom_add, countFn_1600]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1700 : sumFrom upperFn 0 1700 = 1096414 := by
  rw [show (1700 : ℕ) = 1600 + 100 by rfl, sumFrom_add, upperFn_1600]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1800 : sumFrom countFn 0 1800 = 278 := by
  rw [show (1800 : ℕ) = 1700 + 100 by rfl, sumFrom_add, countFn_1700]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1800 : sumFrom upperFn 0 1800 = 1103272 := by
  rw [show (1800 : ℕ) = 1700 + 100 by rfl, sumFrom_add, upperFn_1700]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_1900 : sumFrom countFn 0 1900 = 290 := by
  rw [show (1900 : ℕ) = 1800 + 100 by rfl, sumFrom_add, countFn_1800]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_1900 : sumFrom upperFn 0 1900 = 1109758 := by
  rw [show (1900 : ℕ) = 1800 + 100 by rfl, sumFrom_add, upperFn_1800]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2000 : sumFrom countFn 0 2000 = 303 := by
  rw [show (2000 : ℕ) = 1900 + 100 by rfl, sumFrom_add, countFn_1900]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2000 : sumFrom upperFn 0 2000 = 1116417 := by
  rw [show (2000 : ℕ) = 1900 + 100 by rfl, sumFrom_add, upperFn_1900]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2100 : sumFrom countFn 0 2100 = 317 := by
  rw [show (2100 : ℕ) = 2000 + 100 by rfl, sumFrom_add, countFn_2000]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2100 : sumFrom upperFn 0 2100 = 1123244 := by
  rw [show (2100 : ℕ) = 2000 + 100 by rfl, sumFrom_add, upperFn_2000]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2200 : sumFrom countFn 0 2200 = 327 := by
  rw [show (2200 : ℕ) = 2100 + 100 by rfl, sumFrom_add, countFn_2100]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2200 : sumFrom upperFn 0 2200 = 1127922 := by
  rw [show (2200 : ℕ) = 2100 + 100 by rfl, sumFrom_add, upperFn_2100]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2300 : sumFrom countFn 0 2300 = 342 := by
  rw [show (2300 : ℕ) = 2200 + 100 by rfl, sumFrom_add, countFn_2200]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2300 : sumFrom upperFn 0 2300 = 1134592 := by
  rw [show (2300 : ℕ) = 2200 + 100 by rfl, sumFrom_add, upperFn_2200]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2400 : sumFrom countFn 0 2400 = 357 := by
  rw [show (2400 : ℕ) = 2300 + 100 by rfl, sumFrom_add, countFn_2300]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2400 : sumFrom upperFn 0 2400 = 1140959 := by
  rw [show (2400 : ℕ) = 2300 + 100 by rfl, sumFrom_add, upperFn_2300]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2500 : sumFrom countFn 0 2500 = 367 := by
  rw [show (2500 : ℕ) = 2400 + 100 by rfl, sumFrom_add, countFn_2400]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2500 : sumFrom upperFn 0 2500 = 1145053 := by
  rw [show (2500 : ℕ) = 2400 + 100 by rfl, sumFrom_add, upperFn_2400]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2600 : sumFrom countFn 0 2600 = 378 := by
  rw [show (2600 : ℕ) = 2500 + 100 by rfl, sumFrom_add, countFn_2500]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2600 : sumFrom upperFn 0 2600 = 1149372 := by
  rw [show (2600 : ℕ) = 2500 + 100 by rfl, sumFrom_add, upperFn_2500]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2700 : sumFrom countFn 0 2700 = 393 := by
  rw [show (2700 : ℕ) = 2600 + 100 by rfl, sumFrom_add, countFn_2600]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2700 : sumFrom upperFn 0 2700 = 1155019 := by
  rw [show (2700 : ℕ) = 2600 + 100 by rfl, sumFrom_add, upperFn_2600]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2800 : sumFrom countFn 0 2800 = 407 := by
  rw [show (2800 : ℕ) = 2700 + 100 by rfl, sumFrom_add, countFn_2700]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2800 : sumFrom upperFn 0 2800 = 1160121 := by
  rw [show (2800 : ℕ) = 2700 + 100 by rfl, sumFrom_add, upperFn_2700]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_2900 : sumFrom countFn 0 2900 = 419 := by
  rw [show (2900 : ℕ) = 2800 + 100 by rfl, sumFrom_add, countFn_2800]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_2900 : sumFrom upperFn 0 2900 = 1164342 := by
  rw [show (2900 : ℕ) = 2800 + 100 by rfl, sumFrom_add, upperFn_2800]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3000 : sumFrom countFn 0 3000 = 430 := by
  rw [show (3000 : ℕ) = 2900 + 100 by rfl, sumFrom_add, countFn_2900]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3000 : sumFrom upperFn 0 3000 = 1168081 := by
  rw [show (3000 : ℕ) = 2900 + 100 by rfl, sumFrom_add, upperFn_2900]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3100 : sumFrom countFn 0 3100 = 442 := by
  rw [show (3100 : ℕ) = 3000 + 100 by rfl, sumFrom_add, countFn_3000]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3100 : sumFrom upperFn 0 3100 = 1172026 := by
  rw [show (3100 : ℕ) = 3000 + 100 by rfl, sumFrom_add, upperFn_3000]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3200 : sumFrom countFn 0 3200 = 452 := by
  rw [show (3200 : ℕ) = 3100 + 100 by rfl, sumFrom_add, countFn_3100]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3200 : sumFrom upperFn 0 3200 = 1175201 := by
  rw [show (3200 : ℕ) = 3100 + 100 by rfl, sumFrom_add, upperFn_3100]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3300 : sumFrom countFn 0 3300 = 463 := by
  rw [show (3300 : ℕ) = 3200 + 100 by rfl, sumFrom_add, countFn_3200]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3300 : sumFrom upperFn 0 3300 = 1178599 := by
  rw [show (3300 : ℕ) = 3200 + 100 by rfl, sumFrom_add, upperFn_3200]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3400 : sumFrom countFn 0 3400 = 478 := by
  rw [show (3400 : ℕ) = 3300 + 100 by rfl, sumFrom_add, countFn_3300]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3400 : sumFrom upperFn 0 3400 = 1183092 := by
  rw [show (3400 : ℕ) = 3300 + 100 by rfl, sumFrom_add, upperFn_3300]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3500 : sumFrom countFn 0 3500 = 489 := by
  rw [show (3500 : ℕ) = 3400 + 100 by rfl, sumFrom_add, countFn_3400]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3500 : sumFrom upperFn 0 3500 = 1186280 := by
  rw [show (3500 : ℕ) = 3400 + 100 by rfl, sumFrom_add, upperFn_3400]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3600 : sumFrom countFn 0 3600 = 503 := by
  rw [show (3600 : ℕ) = 3500 + 100 by rfl, sumFrom_add, countFn_3500]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3600 : sumFrom upperFn 0 3600 = 1190233 := by
  rw [show (3600 : ℕ) = 3500 + 100 by rfl, sumFrom_add, upperFn_3500]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3700 : sumFrom countFn 0 3700 = 516 := by
  rw [show (3700 : ℕ) = 3600 + 100 by rfl, sumFrom_add, countFn_3600]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3700 : sumFrom upperFn 0 3700 = 1193802 := by
  rw [show (3700 : ℕ) = 3600 + 100 by rfl, sumFrom_add, upperFn_3600]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3800 : sumFrom countFn 0 3800 = 528 := by
  rw [show (3800 : ℕ) = 3700 + 100 by rfl, sumFrom_add, countFn_3700]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3800 : sumFrom upperFn 0 3800 = 1197008 := by
  rw [show (3800 : ℕ) = 3700 + 100 by rfl, sumFrom_add, upperFn_3700]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_3900 : sumFrom countFn 0 3900 = 539 := by
  rw [show (3900 : ℕ) = 3800 + 100 by rfl, sumFrom_add, countFn_3800]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_3900 : sumFrom upperFn 0 3900 = 1199869 := by
  rw [show (3900 : ℕ) = 3800 + 100 by rfl, sumFrom_add, upperFn_3800]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4000 : sumFrom countFn 0 4000 = 550 := by
  rw [show (4000 : ℕ) = 3900 + 100 by rfl, sumFrom_add, countFn_3900]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4000 : sumFrom upperFn 0 4000 = 1202670 := by
  rw [show (4000 : ℕ) = 3900 + 100 by rfl, sumFrom_add, upperFn_3900]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4100 : sumFrom countFn 0 4100 = 565 := by
  rw [show (4100 : ℕ) = 4000 + 100 by rfl, sumFrom_add, countFn_4000]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4100 : sumFrom upperFn 0 4100 = 1206384 := by
  rw [show (4100 : ℕ) = 4000 + 100 by rfl, sumFrom_add, upperFn_4000]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4200 : sumFrom countFn 0 4200 = 574 := by
  rw [show (4200 : ℕ) = 4100 + 100 by rfl, sumFrom_add, countFn_4100]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4200 : sumFrom upperFn 0 4200 = 1208561 := by
  rw [show (4200 : ℕ) = 4100 + 100 by rfl, sumFrom_add, upperFn_4100]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4300 : sumFrom countFn 0 4300 = 590 := by
  rw [show (4300 : ℕ) = 4200 + 100 by rfl, sumFrom_add, countFn_4200]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4300 : sumFrom upperFn 0 4300 = 1212337 := by
  rw [show (4300 : ℕ) = 4200 + 100 by rfl, sumFrom_add, upperFn_4200]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4400 : sumFrom countFn 0 4400 = 599 := by
  rw [show (4400 : ℕ) = 4300 + 100 by rfl, sumFrom_add, countFn_4300]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4400 : sumFrom upperFn 0 4400 = 1214406 := by
  rw [show (4400 : ℕ) = 4300 + 100 by rfl, sumFrom_add, upperFn_4300]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4500 : sumFrom countFn 0 4500 = 610 := by
  rw [show (4500 : ℕ) = 4400 + 100 by rfl, sumFrom_add, countFn_4400]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4500 : sumFrom upperFn 0 4500 = 1216884 := by
  rw [show (4500 : ℕ) = 4400 + 100 by rfl, sumFrom_add, upperFn_4400]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4600 : sumFrom countFn 0 4600 = 622 := by
  rw [show (4600 : ℕ) = 4500 + 100 by rfl, sumFrom_add, countFn_4500]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4600 : sumFrom upperFn 0 4600 = 1219528 := by
  rw [show (4600 : ℕ) = 4500 + 100 by rfl, sumFrom_add, upperFn_4500]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4700 : sumFrom countFn 0 4700 = 634 := by
  rw [show (4700 : ℕ) = 4600 + 100 by rfl, sumFrom_add, countFn_4600]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4700 : sumFrom upperFn 0 4700 = 1222115 := by
  rw [show (4700 : ℕ) = 4600 + 100 by rfl, sumFrom_add, upperFn_4600]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4800 : sumFrom countFn 0 4800 = 646 := by
  rw [show (4800 : ℕ) = 4700 + 100 by rfl, sumFrom_add, countFn_4700]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4800 : sumFrom upperFn 0 4800 = 1224644 := by
  rw [show (4800 : ℕ) = 4700 + 100 by rfl, sumFrom_add, upperFn_4700]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_4900 : sumFrom countFn 0 4900 = 654 := by
  rw [show (4900 : ℕ) = 4800 + 100 by rfl, sumFrom_add, countFn_4800]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_4900 : sumFrom upperFn 0 4900 = 1226299 := by
  rw [show (4900 : ℕ) = 4800 + 100 by rfl, sumFrom_add, upperFn_4800]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5000 : sumFrom countFn 0 5000 = 669 := by
  rw [show (5000 : ℕ) = 4900 + 100 by rfl, sumFrom_add, countFn_4900]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5000 : sumFrom upperFn 0 5000 = 1229336 := by
  rw [show (5000 : ℕ) = 4900 + 100 by rfl, sumFrom_add, upperFn_4900]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5100 : sumFrom countFn 0 5100 = 681 := by
  rw [show (5100 : ℕ) = 5000 + 100 by rfl, sumFrom_add, countFn_5000]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5100 : sumFrom upperFn 0 5100 = 1231719 := by
  rw [show (5100 : ℕ) = 5000 + 100 by rfl, sumFrom_add, upperFn_5000]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5200 : sumFrom countFn 0 5200 = 692 := by
  rw [show (5200 : ℕ) = 5100 + 100 by rfl, sumFrom_add, countFn_5100]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5200 : sumFrom upperFn 0 5200 = 1233862 := by
  rw [show (5200 : ℕ) = 5100 + 100 by rfl, sumFrom_add, upperFn_5100]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5300 : sumFrom countFn 0 5300 = 702 := by
  rw [show (5300 : ℕ) = 5200 + 100 by rfl, sumFrom_add, countFn_5200]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5300 : sumFrom upperFn 0 5300 = 1235771 := by
  rw [show (5300 : ℕ) = 5200 + 100 by rfl, sumFrom_add, upperFn_5200]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5400 : sumFrom countFn 0 5400 = 712 := by
  rw [show (5400 : ℕ) = 5300 + 100 by rfl, sumFrom_add, countFn_5300]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5400 : sumFrom upperFn 0 5400 = 1237644 := by
  rw [show (5400 : ℕ) = 5300 + 100 by rfl, sumFrom_add, upperFn_5300]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5500 : sumFrom countFn 0 5500 = 725 := by
  rw [show (5500 : ℕ) = 5400 + 100 by rfl, sumFrom_add, countFn_5400]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5500 : sumFrom upperFn 0 5500 = 1240037 := by
  rw [show (5500 : ℕ) = 5400 + 100 by rfl, sumFrom_add, upperFn_5400]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5600 : sumFrom countFn 0 5600 = 738 := by
  rw [show (5600 : ℕ) = 5500 + 100 by rfl, sumFrom_add, countFn_5500]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5600 : sumFrom upperFn 0 5600 = 1242388 := by
  rw [show (5600 : ℕ) = 5500 + 100 by rfl, sumFrom_add, upperFn_5500]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5700 : sumFrom countFn 0 5700 = 750 := by
  rw [show (5700 : ℕ) = 5600 + 100 by rfl, sumFrom_add, countFn_5600]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5700 : sumFrom upperFn 0 5700 = 1244513 := by
  rw [show (5700 : ℕ) = 5600 + 100 by rfl, sumFrom_add, upperFn_5600]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5800 : sumFrom countFn 0 5800 = 760 := by
  rw [show (5800 : ℕ) = 5700 + 100 by rfl, sumFrom_add, countFn_5700]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5800 : sumFrom upperFn 0 5800 = 1246259 := by
  rw [show (5800 : ℕ) = 5700 + 100 by rfl, sumFrom_add, upperFn_5700]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_5900 : sumFrom countFn 0 5900 = 776 := by
  rw [show (5900 : ℕ) = 5800 + 100 by rfl, sumFrom_add, countFn_5800]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_5900 : sumFrom upperFn 0 5900 = 1249004 := by
  rw [show (5900 : ℕ) = 5800 + 100 by rfl, sumFrom_add, upperFn_5800]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6000 : sumFrom countFn 0 6000 = 783 := by
  rw [show (6000 : ℕ) = 5900 + 100 by rfl, sumFrom_add, countFn_5900]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6000 : sumFrom upperFn 0 6000 = 1250185 := by
  rw [show (6000 : ℕ) = 5900 + 100 by rfl, sumFrom_add, upperFn_5900]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6100 : sumFrom countFn 0 6100 = 795 := by
  rw [show (6100 : ℕ) = 6000 + 100 by rfl, sumFrom_add, countFn_6000]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6100 : sumFrom upperFn 0 6100 = 1252174 := by
  rw [show (6100 : ℕ) = 6000 + 100 by rfl, sumFrom_add, upperFn_6000]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6200 : sumFrom countFn 0 6200 = 806 := by
  rw [show (6200 : ℕ) = 6100 + 100 by rfl, sumFrom_add, countFn_6100]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6200 : sumFrom upperFn 0 6200 = 1253969 := by
  rw [show (6200 : ℕ) = 6100 + 100 by rfl, sumFrom_add, upperFn_6100]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6300 : sumFrom countFn 0 6300 = 819 := by
  rw [show (6300 : ℕ) = 6200 + 100 by rfl, sumFrom_add, countFn_6200]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6300 : sumFrom upperFn 0 6300 = 1256056 := by
  rw [show (6300 : ℕ) = 6200 + 100 by rfl, sumFrom_add, upperFn_6200]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6400 : sumFrom countFn 0 6400 = 834 := by
  rw [show (6400 : ℕ) = 6300 + 100 by rfl, sumFrom_add, countFn_6300]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6400 : sumFrom upperFn 0 6400 = 1258427 := by
  rw [show (6400 : ℕ) = 6300 + 100 by rfl, sumFrom_add, upperFn_6300]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6500 : sumFrom countFn 0 6500 = 842 := by
  rw [show (6500 : ℕ) = 6400 + 100 by rfl, sumFrom_add, countFn_6400]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6500 : sumFrom upperFn 0 6500 = 1259671 := by
  rw [show (6500 : ℕ) = 6400 + 100 by rfl, sumFrom_add, upperFn_6400]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6600 : sumFrom countFn 0 6600 = 853 := by
  rw [show (6600 : ℕ) = 6500 + 100 by rfl, sumFrom_add, countFn_6500]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6600 : sumFrom upperFn 0 6600 = 1261354 := by
  rw [show (6600 : ℕ) = 6500 + 100 by rfl, sumFrom_add, upperFn_6500]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6700 : sumFrom countFn 0 6700 = 863 := by
  rw [show (6700 : ℕ) = 6600 + 100 by rfl, sumFrom_add, countFn_6600]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6700 : sumFrom upperFn 0 6700 = 1262862 := by
  rw [show (6700 : ℕ) = 6600 + 100 by rfl, sumFrom_add, upperFn_6600]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6800 : sumFrom countFn 0 6800 = 875 := by
  rw [show (6800 : ℕ) = 6700 + 100 by rfl, sumFrom_add, countFn_6700]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6800 : sumFrom upperFn 0 6800 = 1264647 := by
  rw [show (6800 : ℕ) = 6700 + 100 by rfl, sumFrom_add, upperFn_6700]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_6900 : sumFrom countFn 0 6900 = 887 := by
  rw [show (6900 : ℕ) = 6800 + 100 by rfl, sumFrom_add, countFn_6800]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_6900 : sumFrom upperFn 0 6900 = 1266404 := by
  rw [show (6900 : ℕ) = 6800 + 100 by rfl, sumFrom_add, upperFn_6800]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7000 : sumFrom countFn 0 7000 = 900 := by
  rw [show (7000 : ℕ) = 6900 + 100 by rfl, sumFrom_add, countFn_6900]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7000 : sumFrom upperFn 0 7000 = 1268278 := by
  rw [show (7000 : ℕ) = 6900 + 100 by rfl, sumFrom_add, upperFn_6900]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7100 : sumFrom countFn 0 7100 = 909 := by
  rw [show (7100 : ℕ) = 7000 + 100 by rfl, sumFrom_add, countFn_7000]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7100 : sumFrom upperFn 0 7100 = 1269561 := by
  rw [show (7100 : ℕ) = 7000 + 100 by rfl, sumFrom_add, upperFn_7000]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7200 : sumFrom countFn 0 7200 = 919 := by
  rw [show (7200 : ℕ) = 7100 + 100 by rfl, sumFrom_add, countFn_7100]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7200 : sumFrom upperFn 0 7200 = 1270966 := by
  rw [show (7200 : ℕ) = 7100 + 100 by rfl, sumFrom_add, upperFn_7100]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7300 : sumFrom countFn 0 7300 = 930 := by
  rw [show (7300 : ℕ) = 7200 + 100 by rfl, sumFrom_add, countFn_7200]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7300 : sumFrom upperFn 0 7300 = 1272491 := by
  rw [show (7300 : ℕ) = 7200 + 100 by rfl, sumFrom_add, upperFn_7200]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7400 : sumFrom countFn 0 7400 = 939 := by
  rw [show (7400 : ℕ) = 7300 + 100 by rfl, sumFrom_add, countFn_7300]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7400 : sumFrom upperFn 0 7400 = 1273722 := by
  rw [show (7400 : ℕ) = 7300 + 100 by rfl, sumFrom_add, upperFn_7300]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7500 : sumFrom countFn 0 7500 = 950 := by
  rw [show (7500 : ℕ) = 7400 + 100 by rfl, sumFrom_add, countFn_7400]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7500 : sumFrom upperFn 0 7500 = 1275202 := by
  rw [show (7500 : ℕ) = 7400 + 100 by rfl, sumFrom_add, upperFn_7400]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7600 : sumFrom countFn 0 7600 = 965 := by
  rw [show (7600 : ℕ) = 7500 + 100 by rfl, sumFrom_add, countFn_7500]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7600 : sumFrom upperFn 0 7600 = 1277195 := by
  rw [show (7600 : ℕ) = 7500 + 100 by rfl, sumFrom_add, upperFn_7500]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7700 : sumFrom countFn 0 7700 = 977 := by
  rw [show (7700 : ℕ) = 7600 + 100 by rfl, sumFrom_add, countFn_7600]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7700 : sumFrom upperFn 0 7700 = 1278769 := by
  rw [show (7700 : ℕ) = 7600 + 100 by rfl, sumFrom_add, upperFn_7600]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7800 : sumFrom countFn 0 7800 = 987 := by
  rw [show (7800 : ℕ) = 7700 + 100 by rfl, sumFrom_add, countFn_7700]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7800 : sumFrom upperFn 0 7800 = 1280064 := by
  rw [show (7800 : ℕ) = 7700 + 100 by rfl, sumFrom_add, upperFn_7700]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_7900 : sumFrom countFn 0 7900 = 997 := by
  rw [show (7900 : ℕ) = 7800 + 100 by rfl, sumFrom_add, countFn_7800]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_7900 : sumFrom upperFn 0 7900 = 1281341 := by
  rw [show (7900 : ℕ) = 7800 + 100 by rfl, sumFrom_add, upperFn_7800]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_8000 : sumFrom countFn 0 8000 = 1007 := by
  rw [show (8000 : ℕ) = 7900 + 100 by rfl, sumFrom_add, countFn_7900]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_8000 : sumFrom upperFn 0 8000 = 1282606 := by
  rw [show (8000 : ℕ) = 7900 + 100 by rfl, sumFrom_add, upperFn_7900]
  rfl
set_option maxRecDepth 4096 in
private theorem countFn_8001 : sumFrom countFn 0 8001 = 1007 := by
  rw [show (8001 : ℕ) = 8000 + 1 by rfl, sumFrom_add, countFn_8000]
  rfl
set_option maxRecDepth 4096 in
private theorem upperFn_8001 : sumFrom upperFn 0 8001 = 1282606 := by
  rw [show (8001 : ℕ) = 8000 + 1 by rfl, sumFrom_add, upperFn_8000]
  rfl

private theorem count_exact : Nat.primeCounting' 8001 = 1007 := by
  rw [← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_eq_filter_range,
    Finset.card_eq_sum_ones, Finset.sum_filter, ← countFn_8001, sumFrom_eq_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h := tablePrime_iff n (by have := Finset.mem_range.mp hn; omega)
  simp [countFn, ← h]

private theorem tail_sum_exact :
    (∑ n ∈ (Finset.range 8001).filter (fun n => 11 ≤ n ∧ Nat.Prime n),
        (1000000 / n + 1 : ℕ)) = 1282606 := by
  rw [Finset.sum_filter, ← upperFn_8001, sumFrom_eq_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h := tablePrime_iff n (by have := Finset.mem_range.mp hn; omega)
  simp [upperFn, ← h, Bool.and_eq_true]

private theorem reciprocal_le_scaled (n : ℕ) (hn : 0 < n) :
    1 / (n : ℝ) ≤ ((1000000 / n + 1 : ℕ) : ℝ) / 1000000 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnat : 1000000 ≤ (1000000 / n + 1) * n := by
    have hdiv := Nat.div_add_mod 1000000 n
    have hmod := Nat.mod_lt 1000000 hn
    rw [Nat.add_mul, one_mul, Nat.mul_comm (1000000 / n)]
    omega
  have hr : (1000000 : ℝ) ≤ ((1000000 / n + 1 : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast hnat
  exact (div_le_div_iff₀ hnR (by norm_num)).2 (by simpa using hr)

private theorem wheel_chain (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c = (1282606 : ℝ) / 1000000) : a ≤ (1282606 : ℝ) / 1000000 :=
  hab.trans (hbc.trans hc.le)
set_option maxRecDepth 4096 in
private theorem first_tail_bound :
    (∑ i ∈ Finset.Ico 4 1000, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) ≤ 1282606 / 1000000 := by
  classical
  let f := fun n : ℕ => (1 : ℝ) / (n : ℝ)
  let e : ℕ ↪ ℕ := ⟨Nat.nth Nat.Prime,
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective⟩
  let s := (Finset.range 8001).filter (fun n => 11 ≤ n ∧ Nat.Prime n)
  have hsub : (Finset.Ico 4 1000).map e ⊆ s := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hil, hiu⟩ := Finset.mem_Ico.mp hi
    have hlt : Nat.nth Nat.Prime i < 8001 := by
      by_contra! hh
      have hmono := Nat.monotone_primeCounting' hh
      rw [Nat.primeCounting'_nth_eq, count_exact] at hmono
      omega
    have hlow := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hil
    rw [Nat.nth_prime_four_eq_eleven] at hlow
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt, hlow, Nat.prime_nth_prime i⟩
  have h₁ : (∑ i ∈ Finset.Ico 4 1000, f (Nat.nth Nat.Prime i)) ≤ ∑ n ∈ s, f n := by
    change (∑ i ∈ Finset.Ico 4 1000, f (e i)) ≤ _
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by dsimp [f]; positivity)
  have h₂ : (∑ n ∈ s, f n) ≤
      ∑ n ∈ s, ((1000000 / n + 1 : ℕ) : ℝ) / 1000000 := by
    apply Finset.sum_le_sum
    intro n hn
    apply reciprocal_le_scaled
    have := (Finset.mem_filter.mp hn).2.1
    omega
  have h₃ : (∑ n ∈ s, ((1000000 / n + 1 : ℕ) : ℝ) / 1000000) =
      (1282606 : ℝ) / 1000000 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    have hh : (∑ n ∈ s, (1000000 / n + 1 : ℕ)) = 1282606 := tail_sum_exact
    rw [hh]
    norm_num
  change (∑ i ∈ Finset.Ico 4 1000, f (Nat.nth Nat.Prime i)) ≤ 1282606 / 1000000
  generalize (∑ i ∈ Finset.Ico 4 1000, f (Nat.nth Nat.Prime i)) = a at h₁ ⊢
  generalize (∑ n ∈ s, f n) = b at h₁ h₂
  generalize (∑ n ∈ s, ((1000000 / n + 1 : ℕ) : ℝ) / 1000000) = c at h₂ h₃
  exact wheel_chain a b c h₁ h₂ h₃

private theorem count7900 : Nat.primeCounting' 7900 = 997 := by
  rw [← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_eq_filter_range,
    Finset.card_eq_sum_ones, Finset.sum_filter, ← countFn_7900, sumFrom_eq_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h := tablePrime_iff n (by have := Finset.mem_range.mp hn; omega)
  simp [countFn, ← h]

private theorem prime_ge_7900 (i : ℕ) (hi : 1000 ≤ i) : 7900 ≤ Nat.nth Nat.Prime i := by
  by_contra! h
  have hcnt := Nat.monotone_primeCounting' h.le
  rw [Nat.primeCounting'_nth_eq, count7900] at hcnt
  omega

private theorem sum_last_block :
    (∑ i ∈ Finset.Ico 1000 3650, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) ≤
      2650 * (1 / (7900 : ℝ)) := by
  calc
    _ ≤ ∑ _ ∈ Finset.Ico (1000 : ℕ) 3650, (1 : ℝ) / 7900 := by
      apply Finset.sum_le_sum
      intro i hi
      have hb := prime_ge_7900 i (Finset.mem_Ico.mp hi).1
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hb
    _ = _ := by norm_num [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

set_option maxRecDepth 4096 in
theorem target_bound : FrontierAPoleR1868Bound 3650 := by
  refine ⟨3650, by norm_num, ?_⟩
  rw [← Finset.sum_Ico_consecutive _ (by norm_num : (4 : ℕ) ≤ 1000)
    (by norm_num : (1000 : ℕ) ≤ 3650)]
  let a : ℝ := ∑ i ∈ Finset.Ico 4 1000, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)
  let b : ℝ := ∑ i ∈ Finset.Ico 1000 3650, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)
  change a + b < _
  have ha : a ≤ 1282606 / 1000000 := first_tail_bound
  have hb : b ≤ 2650 * (1 / (7900 : ℝ)) := sum_last_block
  generalize a = x at ha ⊢
  generalize b = y at hb ⊢
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound
