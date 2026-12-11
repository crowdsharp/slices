/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/b36-mod3-prime-race-normalized-peak-2000/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Normalized mod-3 Prime-Race Excess Peak max_{10≤N≤2000} (π(N; 3, 2) − π(N; 3, 1)) log N / √N ≥ C (`max_{10 <= N <= 2000} (pi(N; 3, 2) - pi(N; 3, 1)) * log(N) / sqrt(N) >= C  (4 * log(59) / sqrt(59) = 2.123401...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, 10 ≤ N ∧ N ≤ 2000 ∧ C * Real.sqrt (N : ℝ) ≤ (((((Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ p % 3 = 2)).card : ℝ) - (((Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ p % 3 = 1)).card : ℝ)) * Real.log (N : ℝ))

private def trial (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (n%(k+2) ≠ 0) && trial n k

private theorem trial_correct (n k : ℕ) :
    trial n k = true ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬d ∣ n := by
  induction k with
  | zero => simp only [trial,true_iff]; intro d hd hdp; omega
  | succ k ih =>
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,ih,Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨ht,h⟩ d hmin hmax
      by_cases he : d=k+2
      · simpa only [he] using ht
      · exact h d hmin (by omega)
    · intro h
      exact ⟨h (k+2) (by omega) (by omega),fun d hd hdp => h d hd (by omega)⟩

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n (n.sqrt-1)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_correct]
  exact and_congr_right fun _ => ⟨fun h d hd hb => h d hd (by omega),
    fun h d hd hb => h d hd (by omega)⟩

private def count (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => count p n + if p n = true then 1 else 0

private theorem count_range (p : ℕ → Bool) (n : ℕ) :
    count p n = ((Finset.range n).filter (fun x => p x = true)).card := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simpa only [count,ih,Finset.sum_boole,Nat.cast_id] using
      (Finset.sum_range_succ (fun x => if p x = true then (1 : ℕ) else 0) n).symm

private theorem count_Icc (p : ℕ → Bool) (lo hi : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, p n = true ↔ lo ≤ n ∧ P n) :
    (((Finset.Icc lo hi).filter P).card) = count p (hi+1) := by
  rw [count_range]
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc,Nat.lt_succ_iff,hP]
  tauto

private def primeAt (lo : ℕ) (R : ℕ → Bool) (n : ℕ) : Bool :=
  decide (lo≤n) && primeTest n && R n

private theorem primeAt_correct (lo n : ℕ) (R : ℕ → Bool) :
    primeAt lo R n = true ↔ lo ≤ n ∧ Nat.Prime n ∧ R n = true := by
  simp only [primeAt,Bool.and_eq_true,decide_eq_true_eq,prime_correct,and_assoc]

private theorem prime_count (lo hi : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (R : ℕ → Bool) (hR : ∀ x, R x = true ↔ P x) :
    (((Finset.Icc lo hi).filter (fun x => Nat.Prime x ∧ P x)).card) =
      count (primeAt lo R) (hi+1) := by
  apply count_Icc
  intro n
  rw [primeAt_correct,hR]

private theorem rcount (r : ℕ) :
    ((Finset.Icc 2 59).filter (fun p => Nat.Prime p ∧ p%3=r)).card =
      count (primeAt 2 (fun p => decide (p%3=r))) 60 :=
  prime_count 2 59 _ _ (fun _ => by simp only [decide_eq_true_eq])

theorem target_bound : target_pred (53/25 : ℝ) := by
  refine ⟨59,by norm_num,by norm_num,?_⟩
  rw [rcount 2,rcount 1]
  have ha : count (primeAt 2 (fun p => decide (p%3=2))) 60 = 10 := by decide +kernel
  have hb : count (primeAt 2 (fun p => decide (p%3=1))) 60 = 6 := by decide +kernel
  rw [ha,hb]
  have h1 : Real.log (64/59 : ℝ) ≤ 5/59 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64/59)
    norm_num at h ⊢
    linarith
  have h2 : Real.log 59 + Real.log (64/59 : ℝ) = 6*Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    rw [show (59 : ℝ)*(64/59) = 2^6 by norm_num,Real.log_pow]
    norm_num
  have hs : Real.sqrt 59 ≤ 7682/1000 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith [Real.log_two_gt_d9]

#print axioms target_bound

end SharpBounds
