import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b100-legendre-v2-fact-32/ (exclude .lake/) -/


namespace SharpBounds

/-- Legendre Valuation v_{2}(32!) ≥ C (Exact 31) (Exact 2-adic valuation of 32!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 8, 32 / (2 ^ j) : ℕ) : ℝ) ∧
  (2 ^ 31 ∣ Nat.factorial 32)

theorem target_bound : target_pred (31) := by
  refine ⟨?_, ?_⟩
  · have h : (∑ j ∈ Finset.Icc (1 : ℕ) 8, 32 / (2 ^ j) : ℕ) = 31 := by decide +kernel
    rw [h]
    norm_num
  · have hfac32 : Nat.factorial 32 = 263130836933693530167218012160000000 := rfl
    exact ⟨122529844256906551386796875, by rw [hfac32]; rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
