/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under po/b32-polignac-second-exception-149/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Certified count `≥ C` of odd non-Romanoff integers in `[5, 199]` (`C = 2` exact via `127` and `149`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 5 199).filter (fun n =>
    Odd n ∧ ∀ p k : ℕ, Nat.Prime p → 1 ≤ k → p + 2 ^ k ≠ n)).card : ℝ)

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

private theorem not_represented_149 (p k : ℕ) (hp : Nat.Prime p) (hk : 1 ≤ k) :
    p + 2 ^ k ≠ 149 := by
  intro h
  have hk' : k ≤ 7 := by
    by_contra! hbig
    have hpw : (2 : ℕ) ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hbig
    norm_num at hpw
    omega
  interval_cases k <;> norm_num at h
  · have hval : p = 147 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 145 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 141 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 133 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 117 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 85 := by omega
    rw [hval] at hp
    norm_num at hp
  · have hval : p = 21 := by omega
    rw [hval] at hp
    norm_num at hp

theorem target_bound : target_pred 2 := by
  classical
  unfold target_pred
  have hs : ({127, 149} : Finset ℕ) ⊆ (Finset.Icc 5 199).filter (fun n =>
      Odd n ∧ ∀ p k : ℕ, Nat.Prime p → 1 ≤ k → p + 2 ^ k ≠ n) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by simp, by decide, not_represented_127⟩
    · exact Finset.mem_filter.mpr ⟨by simp, by decide, not_represented_149⟩
  have h := Finset.card_le_card hs
  norm_num at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
