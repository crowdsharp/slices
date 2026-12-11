/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/b42-firoozbakht-power-ratio-min-27-25/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Exact Firoozbakht Integer-Power Ratio Floor min_{1 ≤ n ≤ 20} p_n^{n+1} / p_{n+1}^n ≥ C (> 1) (`min_{1 <= n <= 20} p_n^(n + 1) / p_{n+1}^n >= C  (1 -> sharp 27/25 = 1.08 at n = 2: 3^3 / 5^2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ (Finset.Icc 2 73).filter Nat.Prime, ∀ q ∈ (Finset.Icc 2 73).filter Nat.Prime, p < q → (∀ m ∈ Finset.Icc (p + 1) (q - 1), ¬ Nat.Prime m) → (let n := ((Finset.Icc 2 p).filter Nat.Prime).card; 1 ≤ n ∧ n ≤ 20 → C * ((q ^ n : ℕ) : ℝ) ≤ ((p ^ (n + 1) : ℕ) : ℝ))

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
  decide (q ≠ 0) && decide (27*q^n ≤ 25*p^(n+1))

section Verification
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
private theorem chunk0 : scanOK testGap 2 71 = true := by decide +kernel
end Verification

private theorem gp p (hl : 2 ≤ p) (hu : p ≤ 72) (hp : p.Prime) : testGap p = true := by
  exact scan_spec _ _ _ p (by omega) (by omega) hp chunk0

theorem target_bound : target_pred (27/25) := by
  intro p hpR q hqR hpq hm
  have hpI := Finset.mem_filter.1 hpR
  have hqI := Finset.mem_filter.1 hqR
  have hlo := (Finset.mem_Icc.1 hpI.1).1
  have hhi := (Finset.mem_Icc.1 hqI.1).2
  have hmin m (h₁ : p<m) (h₂ : m<q) := hm m (Finset.mem_Icc.2 ⟨by omega,by omega⟩)
  have hw := gp p hlo (by omega) hpI.2
  simp only [testGap,Bool.and_eq_true,decide_eq_true_eq] at hw
  have hqr := nextPrime_eq p q hw.1 hmin
  have hpow := Nat.pow_le_pow_left hqr (pc p)
  have H := (Nat.mul_le_mul_left 27 hpow).trans hw.2
  have HR : 27 * (q : ℝ)^(pc p) ≤ 25 * (p : ℝ)^(pc p+1) := by exact_mod_cast H
  dsimp only
  rw [← pc_eq]
  intro _
  push_cast
  nlinarith only [HR]

#print axioms target_bound

end SharpBounds
