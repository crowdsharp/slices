/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b31-firoozbakht-prefix-le-1000/ (exclude .lake/) -/

import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Verified Firoozbakht prefix `1 ≤ k ≤ C` in exact integer form `(p_{k+1})^k < (p_k)^{k+1}` (1-indexed `p_1 = 2`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ C →
    (Nat.nth Nat.Prime k) ^ k < (Nat.nth Nat.Prime (k - 1)) ^ (k + 1)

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

private def nextPrime (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if primeTest (p+1) then p+1 else nextPrime (p+1) k

private theorem nextPrime_spec (p k : ℕ) (h : nextPrime p k ≠ 0) :
    p < nextPrime p k ∧ (nextPrime p k).Prime := by
  induction k generalizing p with
  | zero => exact (h rfl).elim
  | succ k ih =>
    rw [nextPrime] at h ⊢
    by_cases hp : primeTest (p+1) = true
    · simpa only [ite_eq_left hp] using And.intro (Nat.lt_succ_self p) ((prime_correct _).1 hp)
    · rw [ite_eq_right hp] at h ⊢
      obtain ⟨h₁,h₂⟩ := ih _ h
      exact ⟨(Nat.lt_succ_self p).trans h₁, h₂⟩

private theorem nextPrime_eq (p q : ℕ) (h : nextPrime p 64 ≠ 0)
    (hmin : ∀ m, p < m → m < q → ¬m.Prime) :
    q ≤ nextPrime p 64 := by
  obtain ⟨h₁,h₂⟩ := nextPrime_spec p 64 h
  exact le_of_not_gt (fun hlt => hmin _ h₁ hlt h₂)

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

private def pc (p : ℕ) : ℕ := count (primeAt 2 (fun _ => true)) (p+1)

private theorem pc_eq (p : ℕ) :
    pc p = ((Finset.Icc 2 p).filter Nat.Prime).card := by
  simpa only [pc,and_true] using
    (prime_count 2 p (fun _ => True) (fun _ => true) (by simp)).symm

private theorem nth_gap (k : ℕ) :
    Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k+1) ∧
    ∀ m, Nat.nth Nat.Prime k < m → m < Nat.nth Nat.Prime (k+1) → ¬m.Prime := by
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨hm (Nat.lt_succ_self k), ?_⟩
  intro m hl hu hp
  obtain ⟨j, _, he⟩ := Nat.exists_lt_card_nth_eq hp
  rw [← he] at hl hu
  have h₁ := hm.lt_iff_lt.1 hl
  have h₂ := hm.lt_iff_lt.1 hu
  omega

private theorem count_eq (p : ℕ) : pc p = Nat.primeCounting p := by
  rw [pc_eq,← Nat.primesLE_eq_filter_Icc_two,Nat.primesLE_card_eq_primeCounting]

private theorem count_prime (k : ℕ) : pc (Nat.nth Nat.Prime k) = k+1 := by
  rw [count_eq, Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k+1
  rw [Nat.count_succ, ite_eq_left (Nat.prime_nth_prime k)]
  change Nat.primeCounting' (Nat.nth Nat.Prime k) + 1 = k+1
  rw [Nat.primeCounting'_nth_eq]

private theorem count1000 : pc 1000 = 168 := by decide +kernel

private def scanOK (check : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (!primeTest (lo+k) || check (lo+k)) && scanOK check lo k

private theorem scan_spec (check : ℕ → Bool) (lo k p : ℕ) (hl : lo ≤ p) (hu : p < lo+k)
    (hp : p.Prime) (h : scanOK check lo k = true) : check p = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [scanOK, Bool.and_eq_true] at h
    by_cases he : p = lo+k
    · subst p
      simpa only [(prime_correct _).2 hp, Bool.not_true, Bool.false_or] using h.1
    · exact ih (by omega) h.2

private def testGap (p : ℕ) :=
  let q := nextPrime p 64
  let n := pc p
  decide (q ≠ 0) && decide (q^n < p^(n+1))

section Verification
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
private theorem chunk0 : scanOK testGap 2 100 = true := by decide +kernel
private theorem chunk1 : scanOK testGap 102 100 = true := by decide +kernel
private theorem chunk2 : scanOK testGap 202 100 = true := by decide +kernel
private theorem chunk3 : scanOK testGap 302 100 = true := by decide +kernel
private theorem chunk4 : scanOK testGap 402 100 = true := by decide +kernel
private theorem chunk5 : scanOK testGap 502 100 = true := by decide +kernel
private theorem chunk6 : scanOK testGap 602 100 = true := by decide +kernel
private theorem chunk7 : scanOK testGap 702 100 = true := by decide +kernel
private theorem chunk8 : scanOK testGap 802 100 = true := by decide +kernel
private theorem chunk9 : scanOK testGap 902 99 = true := by decide +kernel
end Verification

private theorem gp p (hl : 2 ≤ p) (hu : p ≤ 1000) (hp : p.Prime) : testGap p = true := by
  by_cases h : p < 102
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk0
  by_cases h : p < 202
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk1
  by_cases h : p < 302
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk2
  by_cases h : p < 402
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk3
  by_cases h : p < 502
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk4
  by_cases h : p < 602
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk5
  by_cases h : p < 702
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk6
  by_cases h : p < 802
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk7
  by_cases h : p < 902
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk8
  exact scan_spec _ _ _ p (by omega) (by omega) hp chunk9

theorem target_bound : target_pred 168 := by
  refine ⟨by norm_num, ?_⟩
  intro k hk hkC
  have hkC' : k ≤ 168 := by exact_mod_cast hkC
  let j := k-1
  let p := Nat.nth Nat.Prime j
  let q := Nat.nth Nat.Prime (j+1)
  have hj : j+1 = k := by dsimp [j]; omega
  have hp := Nat.prime_nth_prime j
  have hpNo : p ≤ 1000 := by
    have hc : Nat.count Nat.Prime (1000+1) = 168 := by
      change Nat.primeCounting 1000 = 168
      rw [← count_eq,count1000]
    have hj' : j < Nat.count Nat.Prime (1000+1) := by rw [hc]; omega
    exact Nat.lt_succ_iff.1 (Nat.nth_lt_of_lt_count hj')
  have hpc : pc p = k := (count_prime j).trans hj
  have hw := gp p hp.two_le hpNo hp
  simp only [testGap,Bool.and_eq_true,decide_eq_true_eq] at hw
  have hqr : q ≤ nextPrime p 64 := nextPrime_eq p q hw.1 (nth_gap j).2
  have hGap := (Nat.pow_le_pow_left hqr (pc p)).trans_lt hw.2
  rw [hpc] at hGap
  dsimp only [p,q] at hGap
  rw [hj] at hGap
  exact hGap

#print axioms target_bound

end SharpBounds
