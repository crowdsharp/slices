import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b33-heegner-stark-class-number-one-max-d/ (exclude .lake/) -/


namespace SharpBounds

/-- Baker–Heegner–Stark Maximum Imaginary Quadratic Fundamental Discriminant |d| With Class Number h(−d) = 1 (`max {d in {3,4,7,8,11,19,43,67,163}} = C = 163  (complete list of h(-d) = 1 fundamental discriminants)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ d : ℕ, d ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ) → (d : ℝ) ≤ C ∧ (∃ d0 ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ), C ≤ (d0 : ℝ))

theorem target_bound : target_pred (163) := by
  intro d hd
  refine ⟨?_, 163, by decide, le_rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
