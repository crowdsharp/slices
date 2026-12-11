/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b42-liouville-sum-peak-le-200/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Peak Summatory Liouville Discrepancy max_{1 ≤ m ≤ 200} |L(m)| = max_{m≤200} |∑_{n=1}^m (−1)^{Ω(n)}| ≤ C (`max_{1 <= m <= 200} |sum_{n=1..m} (-1)^Omega(n)| <= C  (20 -> sharp 16)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m ∈ Finset.Icc 1 200, (((Finset.Icc 1 m).sum (fun n => (-1 : ℤ) ^ (Nat.primeFactorsList n).length)).natAbs : ℝ) ≤ C

private def prefixSum : ℕ → ℤ
  | 0 => 0
  | n + 1 => prefixSum n + (-1 : ℤ) ^ (Nat.primeFactorsList (n + 1)).length

private theorem prefix_sum_eq (n : ℕ) :
    prefixSum n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (Nat.primeFactorsList k).length := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega)]; simp [prefixSum, ih]

private def checked (n : ℕ) (z : ℤ) : ℕ → Bool
  | 0 => decide (z.natAbs ≤ 16)
  | fuel + 1 => decide (z.natAbs ≤ 16) &&
      checked (n + 1) (z + (-1 : ℤ) ^ (Nat.primeFactorsList (n + 1)).length) fuel

private theorem checked_sound (fuel n : ℕ) (hc : checked n (prefixSum n) fuel = true)
    (m : ℕ) (hl : n ≤ m) (hu : m ≤ n + fuel) : (prefixSum m).natAbs ≤ 16 := by
  induction fuel generalizing n with
  | zero =>
    have he : m = n := by omega
    subst m
    simpa [checked] using hc
  | succ fuel ih =>
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases he : m = n
    · subst m
      exact hc.1
    · exact ih (n + 1) hc.2 (by omega) (by omega)

set_option maxRecDepth 4096 in
private theorem first_checks : checked 0 0 100 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem last_checks : checked 100 (prefixSum 100) 100 = true := by decide +kernel

theorem target_bound : target_pred 16 := by
  intro m hm
  rw [← prefix_sum_eq]
  have h200 : m ≤ 200 := (Finset.mem_Icc.mp hm).2
  by_cases h100 : m ≤ 100
  · exact_mod_cast checked_sound 100 0 first_checks m (by omega) (by omega)
  · exact_mod_cast checked_sound 100 100 last_checks m (by omega) (by omega)

#print axioms target_bound

end SharpBounds
