import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mi/b46-minimal-6ap-primes-terminal-term-157/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Terminal Prime a + 5d ≤ C of a 6-Term Arithmetic Progression of Primes (7, 37, 67, 97, 127, 157) (`min{a + 5*d : d >= 1, forall k in {0..5}, a + k*d prime} <= C  (251 -> sharp 157)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a ∈ Finset.Icc 2 200, ∃ d ∈ Finset.Icc 1 60, (∀ k ∈ Finset.Icc 0 5, Nat.Prime (a + k * d)) ∧ ((a + 5 * d : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (157) := by
  refine ⟨7, Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
    30, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_, le_rfl⟩
  intro k hk
  have h := (Finset.mem_Icc.mp hk).2
  interval_cases k <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
