/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b30-romanoff-polignac-127-witness/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Smallest odd integer `n ≥ 5` with `n ≤ C` not expressible as `p + 2^k` (`p` prime, `k ≥ 1`; `C = 127` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 5 ≤ n ∧ Odd n ∧ (n : ℝ) ≤ C ∧ ∀ (p k : ℕ), Nat.Prime p → 1 ≤ k → p + 2 ^ k ≠ n

private theorem not_represented_127 (p k : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) :
    p + 2 ^ k ≠ 127 := by
  intro h
  have hk' : k ≤ 6 := by
    by_contra! hbig
    have hpw : (2 : ℕ) ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hbig
    norm_num at hpw
    omega
  interval_cases k <;> norm_num at h
  · have hval : p = 125 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 123 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 119 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 111 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 95 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 63 := by omega
    rw [hval] at hp
    norm_num at hp

theorem target_bound : target_pred 127 := by
  exact ⟨127, by norm_num, by decide, by norm_num, not_represented_127⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
