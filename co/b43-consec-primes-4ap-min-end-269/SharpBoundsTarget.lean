import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b43-consec-primes-4ap-min-end-269/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Terminal Prime p + 3d ≤ C of a 4-AP of Consecutive Primes (CPAP-4: 251, 257, 263, 269) (`min{p + 3*d : CPAP-4 (p, p+d, p+2d, p+3d) with 0 primes in between} <= C  (500 -> sharp 269)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p d : ℕ, 1 ≤ d ∧ (∀ j ∈ Finset.Icc 0 3, Nat.Prime (p + j * d)) ∧ (∀ m ∈ Finset.Icc p (p + 3 * d), Nat.Prime m → m = p ∨ m = p + d ∨ m = p + 2 * d ∨ m = p + 3 * d) ∧ ((p + 3 * d : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (269) := by
  refine ⟨251, 6, by decide, ?_, ?_, le_rfl⟩
  · intro j hj
    have h := (Finset.mem_Icc.mp hj).2
    interval_cases j <;> norm_num
  · intro m hm hp
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hm
    change 251 ≤ m at hl
    change m ≤ 269 at hh
    revert hp
    interval_cases m <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
