import Mathlib.Tactic.Linarith
/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b37-short-window-60-primes-3mod4-floor-500/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat

open Classical

namespace SharpBounds

/-- Sliding-Window Prime Floor: Every Interval [k, k + 60] (10 ≤ k ≤ 440) Contains ≥ C Primes ≡ 3 (mod 4) (`min_{10 <= k <= 440} |{p in [k, k + 60] prime : p % 4 = 3}| >= C  (sharp minimum = 3 at k = 284)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ k : ℕ, 10 ≤ k ∧ k ≤ 440 → C ≤ ((((Finset.Icc k (k + 60)).filter (fun p => Nat.Prime p ∧ p % 4 = 3)).card : ℕ) : ℝ)


set_option maxRecDepth 8192
set_option maxHeartbeats 300000

private def smallFactorial : ℕ := 263130836933693530167218012160000000
private theorem smallFactorial_value : (32 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 32 < n < 33².
private def primeTest (n : ℕ) : Bool :=
  if 32 < n ∧ n < 1089 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 32 < n ∧ n < 1089
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 33 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

private def hit (lo m r p : ℕ) : ℕ :=
  if decide (lo ≤ p) && primeTest p && decide (p % m = r) then 1 else 0

private def count (lo m r x : ℕ) : ℕ :=
  ((Finset.Icc lo x).filter (fun p => Nat.Prime p ∧ p % m = r)).card

private theorem count_zero (lo m r : ℕ) : count lo m r 0 = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have ⟨hi, hprime, _⟩ := Finset.mem_filter.mp hp
  have := (Finset.mem_Icc.mp hi).2
  have := hprime.two_le
  omega

private theorem count_succ (lo m r n : ℕ) :
    count lo m r (n + 1) = count lo m r n + hit lo m r (n + 1) := by
  by_cases hlo : lo ≤ n + 1
  · have hmem : n + 1 ∉ Finset.Icc lo n := fun h => by
      have := (Finset.mem_Icc.mp h).2
      omega
    have hins : insert (n + 1) (Finset.Icc lo n) = Finset.Icc lo (n + 1) :=
      by
        ext p
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
    unfold count hit
    rw [← hins, Finset.filter_insert]
    simp only [Bool.and_eq_true, decide_eq_true_eq, prime_correct, hlo, true_and]
    split
    · rw [Finset.card_insert_of_notMem (fun h => hmem (Finset.mem_filter.mp h).1)]
    · rw [Nat.add_zero]
  · have h₁ : Finset.Icc lo (n + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    have h₂ : Finset.Icc lo n = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [count, hit, h₁, h₂, hlo]

private def tally (lo m r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tally lo m r n + hit lo m r (n + 1)

private theorem tally_eq_count (lo m r n : ℕ) : tally lo m r n = count lo m r n := by
  induction n with
  | zero => exact (count_zero lo m r).symm
  | succ n ih => rw [tally, ih, count_succ]

private def windowCount (m r x w : ℕ) : ℕ :=
  ((Finset.Icc (x + 1) (x + w)).filter (fun p => Nat.Prime p ∧ p % m = r)).card

private theorem window_add_prefix (m r x w : ℕ) :
    count 2 m r x + windowCount m r x w = count 2 m r (x + w) := by
  let s := (Finset.Icc 2 x).filter (fun p => Nat.Prime p ∧ p % m = r)
  let t := (Finset.Icc (x + 1) (x + w)).filter (fun p => Nat.Prime p ∧ p % m = r)
  change s.card + t.card = _
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro p hs ht
    have hs' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
    have ht' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
    omega
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext p
  simp only [s, t, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  by_cases hp : p.Prime
  · simp only [hp, true_and]
    have := hp.two_le
    omega
  · simp only [hp, false_and, and_false, or_self]

private def windowAudit (m r w : ℕ) (ok : ℕ → Bool) : ℕ → ℕ × ℕ × Bool
  | 0 => (0, tally 2 m r w, ok (tally 2 m r w))
  | n + 1 =>
    let prev := windowAudit m r w ok n
    let u := prev.1 + hit 2 m r (n + 1)
    let v := prev.2.1 + hit 2 m r (n + 1 + w)
    (u, v, prev.2.2 && ok (v - u))

private theorem windowAudit_spec (m r w : ℕ) (ok : ℕ → Bool) (n : ℕ) :
    (windowAudit m r w ok n).1 = count 2 m r n ∧
    (windowAudit m r w ok n).2.1 = count 2 m r (n + w) ∧
    ((windowAudit m r w ok n).2.2 = true →
      ∀ x ≤ n, ok (windowCount m r x w) = true) := by
  induction n with
  | zero =>
    have hw : windowCount m r 0 w = count 2 m r w := by
      simpa only [count_zero, Nat.zero_add] using window_add_prefix m r 0 w
    simp only [windowAudit, count_zero, tally_eq_count, Nat.zero_add, true_and]
    intro h x hx
    have : x = 0 := by omega
    subst x
    rwa [hw]
  | succ n ih =>
    obtain ⟨ha, hb, ih⟩ := ih
    have hstep : count 2 m r (n + w) + hit 2 m r (n + 1 + w) =
        count 2 m r (n + 1 + w) := by
      rw [show n + 1 + w = n + w + 1 by omega, count_succ]
    simp only [windowAudit, ha, hb, ← count_succ, hstep, Bool.and_eq_true, true_and]
    rintro ⟨hold, hnew⟩ x hx
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · have hs := window_add_prefix m r (n + 1) w
      have hdiff : count 2 m r (n + 1 + w) - count 2 m r (n + 1) =
          windowCount m r (n + 1) w := by omega
      simpa only [hdiff] using hnew
    · exact ih hold x (by omega)

theorem target_bound : target_pred 3 := by
  intro k hk
  let x := k - 1
  have hx : x ≤ 439 := by dsimp [x]; omega
  have hx₁ : x + 1 = k := by dsimp [x]; omega
  have hx₆₁ : x + 61 = k + 60 := by dsimp [x]; omega
  have h : (windowAudit 4 3 61 (fun n => decide (3 ≤ n)) 439).2.2 = true := by decide +kernel
  have hc := (windowAudit_spec 4 3 61 (fun n => decide (3 ≤ n)) 439).2.2 h x hx
  have hc' : 3 ≤ windowCount 4 3 x 61 := of_decide_eq_true hc
  unfold windowCount at hc'
  rw [hx₁, hx₆₁] at hc'
  exact_mod_cast hc'

set_option pp.fullNames true in
#print axioms target_bound
end SharpBounds
