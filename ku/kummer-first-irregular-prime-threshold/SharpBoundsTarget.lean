import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KummerFirstIrregularPrimeThresholdBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KummerFirstIrregularPrimeThresholdBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ku/kummer-first-irregular-prime-threshold/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Kummer's First Irregular Prime Threshold (All Odd Primes 3 ≤ p < C Are Regular, Exact C = 37) (`kummer-first-irregular-prime-threshold`):
    Exact prime threshold C = 37 below which every odd prime is Kummer-regular. -/
def KummerFirstIrregularPrimeThresholdBound (C : ℝ) : Prop :=
  C ≤ 37 ∧
  ∀ p : ℕ, Nat.Prime p → 3 ≤ p → (p : ℝ) < C →
    ∀ k : ℕ, 1 ≤ k → 2 * k + 3 ≤ p →
      ¬ ((p * p) ∣ (∑ a ∈ Finset.Ico 1 p, a ^ (2 * k)))

private def powerSumMod (modulus e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (powerSumMod modulus e k + Nat.powMod k e modulus) % modulus

private theorem powerSumMod_correct (modulus e k : ℕ) :
    powerSumMod modulus e k = (∑ i ∈ Finset.range k, i^e) % modulus := by
  induction k with
  | zero => simp only [powerSumMod, Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
  | succ k hk => rw [powerSumMod, Finset.sum_range_succ, hk, Nat.powMod_def, ← Nat.add_mod]

private theorem regular_checks (p : ℕ)
    (hcheck : (List.range ((p - 3) / 2)).all
      (fun j => decide (powerSumMod (p*p) (2*(j+1)) p ≠ 0)) = true) :
    ∀ k : ℕ, 1 ≤ k → 2*k+3 ≤ p → ¬ (p*p ∣ ∑ a ∈ Finset.Ico 1 p, a^(2*k)) := by
  intro k hk hk₁ hd
  have hj : k - 1 < (p - 3) / 2 := by omega
  have hmod := of_decide_eq_true (List.all_eq_true.mp hcheck (k - 1) (List.mem_range.mpr hj))
  rw [show k - 1 + 1 = k by omega, powerSumMod_correct] at hmod
  have hsum : (∑ i ∈ Finset.Ico 1 p, i^(2*k)) = ∑ i ∈ Finset.range p, i^(2*k) := by
    apply Finset.sum_subset
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    · intro i hi hni
      have hp' := Finset.mem_range.mp hi
      have hz : i = 0 := by
        by_contra hz
        exact hni (Finset.mem_Ico.mpr ⟨by omega, hp'⟩)
      rw [hz, zero_pow (by omega : 2*k ≠ 0)]
  rw [← hsum] at hmod
  exact hmod (Nat.mod_eq_zero_of_dvd hd)

set_option maxRecDepth 2048

theorem target_bound : KummerFirstIrregularPrimeThresholdBound (37) := by
  refine ⟨le_rfl, ?_⟩
  intro p hp hp₃ hp₃₇
  have hle : p < 37 := by exact_mod_cast hp₃₇
  interval_cases p <;> norm_num at hp <;> exact regular_checks _ (by decide)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
