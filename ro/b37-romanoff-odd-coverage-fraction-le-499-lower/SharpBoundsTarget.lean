/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b37-romanoff-odd-coverage-fraction-le-499-lower/ (or sharded slices/ro/b37-romanoff-odd-coverage-fraction-le-499-lower/; exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Empirical Romanoff Odd-Integer Coverage Fraction in [3, 499]: #{n = p + 2ᵏ} / 249 ≥ C (`|{3 <= n <= 499 odd : exists k >= 1, p prime, n = p + 2^k}| / 249 >= C  (242 / 249 = 0.971888...)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 249 ≤ ((((Finset.Icc 3 499).filter (fun n => n % 2 = 1 ∧ ∃ k ∈ Finset.Icc 1 9, ∃ p ∈ Finset.Icc 2 499, Nat.Prime p ∧ p + 2 ^ k = n)).card : ℕ) : ℝ)

private def hasWitness (n : ℕ) : Bool :=
  (List.range 9).any fun j =>
    decide (2 ^ (j + 1) + 2 ≤ n ∧ Nat.Prime (n - 2 ^ (j + 1)))

private def covered : Finset ℕ :=
  (Finset.Icc 3 499).filter fun n => n % 2 = 1 ∧ hasWitness n = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem covered_card : covered.card = 242 := by
  decide +kernel

theorem target_bound : target_pred (242 / 249 : ℝ) := by
  classical
  have h : covered ⊆ (Finset.Icc 3 499).filter
      (fun n => n % 2 = 1 ∧
        ∃ k ∈ Finset.Icc 1 9, ∃ p ∈ Finset.Icc 2 499, Nat.Prime p ∧ p + 2 ^ k = n) := by
    intro n hn
    obtain ⟨hinterval, hodd, hw⟩ := Finset.mem_filter.mp hn
    obtain ⟨j, hj, htest⟩ := List.any_eq_true.mp hw
    have hj' := List.mem_range.mp hj
    obtain ⟨hle, hp⟩ := of_decide_eq_true htest
    refine Finset.mem_filter.mpr ⟨hinterval, hodd, j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      n - 2 ^ (j + 1), Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hp, by omega⟩
    exact (Nat.sub_le n _).trans (Finset.mem_Icc.mp hinterval).2
  have hc := Finset.card_le_card h
  rw [covered_card] at hc
  unfold target_pred
  rw [show (242 / 249 : ℝ) * 249 = 242 by norm_num]
  exact_mod_cast hc

#print axioms SharpBounds.target_bound

end SharpBounds
