import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b45-paley-legendre-character-pv-ratio-p97/ (exclude .lake/) -/


namespace SharpBounds

/-- Normalized Legendre Character Pólya–Vinogradov Peak max_{3≤p≤97 Prime, N<p} |∑_{n=1}^N (n/p)| / (√p log p) ≤ C (`max_{3 <= p <= 97 prime, 1 <= N < p} |sum_{n=1}^N legendre(n, p)| / (sqrt(p) * log p) <= C  (1 -> sharp 1/(sqrt(3) log 3))`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ Finset.Icc 3 97, Nat.Prime p → ∀ N ∈ Finset.Icc 1 (p - 1), |((Finset.Icc 1 N).sum (fun n => if (n ^ ((p - 1) / 2)) % p = 1 then (1 : ℝ) else -1))| / (Real.sqrt (p : ℝ) * Real.log (p : ℝ)) ≤ C

private def pvPeak : ℕ → ℕ
| 3 => 1
| 5 => 1
| 7 => 2
| 11 => 3
| 13 => 2
| 17 => 2
| 19 => 3
| 23 => 5
| 29 => 3
| 31 => 6
| 37 => 4
| 41 => 4
| 43 => 5
| 47 => 8
| 53 => 5
| 59 => 9
| 61 => 4
| 67 => 6
| 71 => 10
| 73 => 5
| 79 => 10
| 83 => 9
| 89 => 6
| 97 => 6
| _ => 0

private def pvPrefix (p : ℕ) : ℕ → ℤ
| 0 => 0
| n + 1 => pvPrefix p n + if (n+1)^((p-1)/2)%p = 1 then 1 else -1

private def pvCheck (p : ℕ) : ℕ → Bool
| 0 => true
| n + 1 => pvCheck p n && decide ((pvPrefix p (n+1)).natAbs ≤ pvPeak p)

private theorem pvCheck_spec (p k : ℕ) (h : pvCheck p k = true) :
    ∀ N ≤ k, (pvPrefix p N).natAbs ≤ pvPeak p := by
  induction k with
  | zero =>
    intro N hN
    have he : N = 0 := by omega
    simp only [he, pvPrefix, Int.natAbs_zero, Nat.zero_le]
  | succ k ih =>
    rw [pvCheck, Bool.and_eq_true] at h
    intro N hN
    rcases eq_or_lt_of_le hN with he | ht
    · rw [he]
      exact of_decide_eq_true h.2
    · exact ih h.1 _ (Nat.le_of_lt_succ ht)

private def pvSqrt (p : ℕ) : ℕ := Nat.sqrt (1000000*p)

private def pvLog (p : ℕ) : ℕ :=
  if p = 3 then 10986 else if p = 7 then 17900 else 6900 * Nat.log 2 p

private theorem pvSqrt_le (p : ℕ) : (pvSqrt p : ℝ)/1000 ≤ Real.sqrt (p : ℝ) := by
  have h : (pvSqrt p)^2 ≤ 1000000*p := Nat.sqrt_le' _
  have hr : ((pvSqrt p : ℝ))^2 ≤ 1000000*(p:ℝ) := by exact_mod_cast h
  apply Real.le_sqrt_of_sq_le
  linarith

private theorem pvLog_le (p : ℕ) (hp : 3 ≤ p) : (pvLog p : ℝ)/10000 ≤ Real.log (p:ℝ) := by
  have hp' : p ≠ 0 := by omega
  by_cases h3 : p = 3
  · subst p
    norm_num [pvLog]
    linarith [Real.log_three_gt_d9]
  by_cases h7 : p = 7
  · subst p
    norm_num [pvLog]
    have h6 := Real.log_le_log (by norm_num : (0:ℝ) < 2*3) (by norm_num : (2:ℝ)*3 ≤ 7)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h6
    linarith [Real.log_three_gt_d9, Real.log_two_gt_d9]
  have hy : (2:ℝ)^Nat.log 2 p ≤ (p:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hp'
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) hy
  rw [Real.log_pow] at hlog
  simp only [pvLog, h3, h7, ite_false, Nat.cast_mul, Nat.cast_ofNat]
  have hh : (69/100:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Nat.log 2 p))]

set_option maxRecDepth 4096

theorem target_bound : target_pred (263/500) := by
  intro p hp hpprime N hN
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_Icc.mp hp
  have hcheck : pvCheck p (p-1) = true ∧ pvPeak p * 10000000000 ≤ 526 * pvSqrt p * pvLog p := by
    interval_cases p <;> norm_num at hpprime
    all_goals exact ⟨rfl, by norm_num [pvPeak, pvSqrt, pvLog]⟩
  have hPrefix (k : ℕ) :
      ((pvPrefix p k : ℤ) : ℝ) = (Finset.Icc 1 k).sum (fun n : ℕ =>
        if n^((p-1)/2)%p = 1 then (1:ℝ) else -1) := by
    induction k with
    | zero =>
      rw [pvPrefix, Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty, Int.cast_zero]
    | succ k ih =>
      rw [pvPrefix, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Int.cast_add, ih]
      by_cases h : (k+1)^((p-1)/2)%p = 1 <;>
        simp only [h, ite_true, ite_false, Int.cast_one, Int.cast_neg]
  have hn : (pvPrefix p N).natAbs ≤ pvPeak p :=
    pvCheck_spec p _ hcheck.1 N (Finset.mem_Icc.mp hN).2
  rw [← hPrefix N, ← Int.cast_abs, ← Nat.cast_natAbs]
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < p by omega))
  apply (div_le_iff₀ (mul_pos hs hlog)).2
  have hscaled : (pvPeak p : ℝ) * 10000000000 ≤ 526 * (pvSqrt p : ℝ) * (pvLog p : ℝ) := by
    exact_mod_cast hcheck.2
  have hrat : (pvPeak p : ℝ) ≤ (263/500:ℝ) * ((pvSqrt p : ℝ)/1000 * ((pvLog p : ℝ)/10000)) := by
    nlinarith only [hscaled]
  exact (Nat.cast_le.mpr hn).trans (hrat.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (pvSqrt_le p) (pvLog_le p hp₁) (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hs.le)
    (by norm_num)))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
