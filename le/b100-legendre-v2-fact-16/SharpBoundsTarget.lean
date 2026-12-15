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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b100-legendre-v2-fact-16/ (exclude .lake/) -/


namespace SharpBounds

/-- Legendre Valuation v_{2}(16!) ≥ C (Exact 15) (Exact 2-adic valuation of 16!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 8, 16 / (2 ^ j) : ℕ) : ℝ) ∧
  (2 ^ 15 ∣ Nat.factorial 16)

theorem target_bound : target_pred (15) := by
  refine ⟨?_, ?_⟩
  · have h : (∑ j ∈ Finset.Icc (1 : ℕ) 8, 16 / (2 ^ j) : ℕ) = 15 := by decide +kernel
    rw [h]
    norm_num
  · have hfac16 : Nat.factorial 16 = 20922789888000 := rfl
    exact ⟨638512875, by rw [hfac16]; rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
