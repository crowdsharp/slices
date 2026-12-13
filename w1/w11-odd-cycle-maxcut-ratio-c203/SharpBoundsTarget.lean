import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-odd-cycle-maxcut-ratio-c203/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-odd-cycle-maxcut-ratio-c203` — Combinatorial Optimization · Max-Cut Odd-Cycle Frustration):
    Odd-Cycle C_203 Exact Maximum Cut Edge Fraction (202/203).
    Exact maximum cut edge density 202/203 of the 203-cycle C_203, strictly below the LP relaxation bound 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ s : ℕ → ℝ,
    s 203 = s 0 →
    (∀ j ∈ Finset.range 203, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 203, ((s (j + 1) - s j) ^ 2) / 4) ≤ C * (203 : ℝ)

theorem target_bound : target_pred (202/203) := by
  refine ⟨by norm_num, ?_⟩
  intro s hcycle hs
  have h0 := hs 0 (Finset.mem_range.mpr (by decide))
  have hnext (j : ℕ) (hj : j < 203) : s (j+1) = 1 ∨ s (j+1) = -1 := by
    by_cases h : j+1 < 203
    · exact hs (j+1) (Finset.mem_range.mpr h)
    · have he : j+1 = 203 := by omega
      rw [he, hcycle]
      exact h0
  obtain ⟨k, hk, hzero⟩ : ∃ k ∈ Finset.range 203, s (k+1) = s k := by
    by_contra hall
    have halt (j : ℕ) (hj : j ≤ 203) : s j = (-1 : ℝ)^j * s 0 := by
      induction j with
      | zero => simp only [pow_zero, one_mul]
      | succ j ih =>
        have hlt : j < 203 := by omega
        have hm := Finset.mem_range.mpr hlt
        have hn : s (j+1) ≠ s j := fun he => hall ⟨j, hm, he⟩
        have hflip : s (j+1) = -s j := by
          rcases hs j hm with h | h <;> rcases hnext j hlt with hr | hr
          · exact (hn (hr.trans h.symm)).elim
          · rw [hr, h]
          · rw [hr, h, neg_neg]
          · exact (hn (hr.trans h.symm)).elim
        rw [hflip, ih (by omega), pow_succ]
        ring
    have hend := halt 203 le_rfl
    rw [hcycle] at hend
    rcases h0 with h | h <;> rw [h] at hend <;> norm_num at hend
  let edge (j : ℕ) := ((s (j+1)-s j)^2) / 4
  have hedgez : edge k = 0 := by simp only [edge, hzero, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div]
  have hedge (j : ℕ) (hj : j ∈ Finset.range 203) : edge j ≤ 1 := by
    rcases hs j hj with h | h <;>
      rcases hnext j (Finset.mem_range.mp hj) with hr | hr <;>
      norm_num [edge, hr, h]
  change (∑ j ∈ Finset.range 203, edge j) ≤ _
  calc
    _ = ∑ j ∈ (Finset.range 203).erase k, edge j := by
      simpa only [hedgez, add_zero] using (Finset.sum_erase_add (Finset.range 203) edge hk).symm
    _ ≤ ∑ _j ∈ (Finset.range 203).erase k, (1 : ℝ) :=
      Finset.sum_le_sum (fun j hj => hedge j (Finset.mem_of_mem_erase hj))
    _ = _ := by
      norm_num only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hk, Finset.card_range,
        Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
