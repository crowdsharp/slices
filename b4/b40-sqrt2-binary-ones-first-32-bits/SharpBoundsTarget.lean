/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sq/b40-sqrt2-binary-ones-first-32-bits/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Binary 1-Bit Count Among First 32 Fractional Bits of √2 − 1 (Exact Balance 16 / 32) (`|{0 <= j < 32 : testBit(floor(2^32 * (sqrt(2) - 1)), j) = true}| >= C  (12 -> sharp 16)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m : ℕ, ((m + 2 ^ 32) ^ 2 ≤ 2 * 2 ^ 64 ∧ 2 * 2 ^ 64 < (m + 1 + 2 ^ 32) ^ 2) → C ≤ ((((Finset.Icc 0 31).filter (fun j => (m / 2 ^ j) % 2 = 1)).card : ℕ) : ℝ)

private theorem radical_block (m : ℕ)
    (h : (m+2^32)^2 ≤ 2*2^64 ∧ 2*2^64 < (m+1+2^32)^2) :
    m = 1779033703 := by
  have hL : (1779033703+2^32:ℕ)^2 ≤ 2*2^64 := by decide +kernel
  have hR : 2*2^64 < (1779033703+1+2^32:ℕ)^2 := by decide +kernel
  by_contra! hh
  rcases lt_or_gt_of_ne hh with hm | hm
  · have h' : (m+1+2^32)^2 ≤ (1779033703+2^32:ℕ)^2 := Nat.pow_le_pow_left (by omega) 2
    exact (not_lt_of_ge (h'.trans hL)) h.2
  · have h' : (1779033703+1+2^32:ℕ)^2 ≤ (m+2^32)^2 := Nat.pow_le_pow_left (by omega) 2
    exact (not_lt_of_ge (h.1.trans' h')) hR

private theorem ones :
    ((Finset.Icc 0 31).filter (fun j => (1779033703 / 2^j)%2=1)).card = 16 := by
  decide +kernel

theorem target_bound : target_pred 16 := by
  intro m hm
  rw [radical_block m hm,ones]
  norm_num

theorem coefficient_ceiling (C : ℝ) (h : target_pred C) : C ≤ 16 := by
  have hc := h 1779033703 (by decide +kernel)
  rw [ones] at hc
  exact hc

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
