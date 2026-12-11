/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b39-lemoine-singular-euler-prefix-29-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Truncated Lemoine Singular-Series Constant 2 ∏_{3≤p≤29} (1 − 1/(p−1)²) ≥ C (`2 * prod_{3 <= p <= 29 prime} (1 - 1 / (p - 1)^2) >= C  (1.33027679...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 2 * (((Finset.Icc 3 29).filter Nat.Prime).prod (fun p => (1 : ℝ) - 1 / (((p : ℝ) - 1) ^ 2)))

theorem target_bound : target_pred (714186915 / 536870912) := by
  unfold target_pred
  have hp : (Finset.Icc 3 29).filter Nat.Prime = {3,5,7,11,13,17,19,23,29} := by decide
  rw [hp]
  norm_num [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]

theorem coefficient_ceiling (C : ℝ) (h : target_pred C) : C ≤ 714186915/536870912 := by
  unfold target_pred at h
  have hp : (Finset.Icc 3 29).filter Nat.Prime = {3,5,7,11,13,17,19,23,29} := by decide
  rw [hp] at h
  norm_num [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton] at h
  exact h

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
