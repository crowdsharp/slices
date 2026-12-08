/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds

set_option maxRecDepth 8192
set_option maxHeartbeats 300000` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/b43-mod6-prime-race-max-imbalance-x300/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Maximum Modulo-6 Prime-Race Discrepancy max_{1 ≤ x ≤ 300} |π(x; 6, 5) − π(x; 6, 1)| ≤ C (`max_{1 <= x <= 300} |pi(x; 6, 5) - pi(x; 6, 1)| <= C  (8 -> sharp 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x ∈ Finset.Icc 1 300, |((((Finset.Icc 5 x).filter (fun p => Nat.Prime p ∧ p % 6 = 5)).card : ℕ) : ℝ) - ((((Finset.Icc 5 x).filter (fun p => Nat.Prime p ∧ p % 6 = 1)).card : ℕ) : ℝ)| ≤ C


private def noDivisor (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (n % (k + 2) != 0) && noDivisor n k

private theorem noDivisor_spec (n k : ℕ) :
    noDivisor n k = true ↔ ∀ d, 2 ≤ d → d ≤ k + 1 → ¬ d ∣ n := by
  induction k with
  | zero => simp only [noDivisor, true_iff]; omega
  | succ k ih =>
    simp only [noDivisor, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨last, earlier⟩ d hd hd'
      by_cases h : d = k + 2
      · simpa [h] using last
      · exact earlier d hd (by omega)
    · intro h
      exact ⟨h (k + 2) (by omega) (by omega), fun d hd hd' => h d hd (by omega)⟩

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisor n (n - 2)

private theorem primeTest_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  rw [primeTest, Bool.and_eq_true, decide_eq_true_eq, noDivisor_spec, Nat.prime_def_lt']
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, fun d hd hd' => h' d hd (by omega)⟩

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
    simp only [Bool.and_eq_true, decide_eq_true_eq, primeTest_spec, hlo, true_and]
    split
    · rw [Finset.card_insert_of_notMem (fun h => hmem (Finset.mem_filter.mp h).1)]
    · rw [Nat.add_zero]
  · have h₁ : Finset.Icc lo (n + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    have h₂ : Finset.Icc lo n = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [count, hit, h₁, h₂, hlo]

private def audit (lo m a b cap : ℕ) : ℕ → ℕ × ℕ × Bool
  | 0 => (0, 0, true)
  | n + 1 =>
    let prev := audit lo m a b cap n
    let u := prev.1 + hit lo m a (n + 1)
    let v := prev.2.1 + hit lo m b (n + 1)
    (u, v, prev.2.2 && decide (u ≤ v + cap) && decide (v ≤ u + cap))

private theorem audit_spec (lo m a b cap n : ℕ) :
    (audit lo m a b cap n).1 = count lo m a n ∧
    (audit lo m a b cap n).2.1 = count lo m b n ∧
    ((audit lo m a b cap n).2.2 = true →
      ∀ x ≤ n, count lo m a x ≤ count lo m b x + cap ∧
               count lo m b x ≤ count lo m a x + cap) := by
  induction n with
  | zero =>
    simp only [audit, count_zero, true_and, true_implies]
    intro x hx
    have : x = 0 := by omega
    subst x
    simp only [count_zero, Nat.zero_add, Nat.zero_le, and_self]
  | succ n ih =>
    obtain ⟨ha, hb, ih⟩ := ih
    simp only [audit, ha, hb, ← count_succ, Bool.and_eq_true, decide_eq_true_eq, true_and]
    rintro ⟨⟨ok, hab⟩, hba⟩ x hx
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · exact ⟨hab, hba⟩
    · exact ih ok x (by omega)

private theorem abs_count_le {lo m a b cap n : ℕ}
    (ok : (audit lo m a b cap n).2.2 = true) {x : ℕ} (hx : x ≤ n) :
    |(count lo m a x : ℝ) - (count lo m b x : ℝ)| ≤ (cap : ℝ) := by
  obtain ⟨hab, hba⟩ := (audit_spec lo m a b cap n).2.2 ok x hx
  apply abs_le.mpr
  constructor
  · have h : (count lo m b x : ℝ) ≤ (count lo m a x : ℝ) + (cap : ℝ) := by
      exact_mod_cast hba
    linarith
  · have h : (count lo m a x : ℝ) ≤ (count lo m b x : ℝ) + (cap : ℝ) := by
      exact_mod_cast hab
    linarith

theorem target_bound : target_pred 5 := by
  intro x hx
  exact abs_count_le (lo := 5) (m := 6) (a := 5) (b := 1) (cap := 5) (n := 300)
    (by rfl) (Finset.mem_Icc.mp hx).2

#print axioms target_bound
end SharpBounds
