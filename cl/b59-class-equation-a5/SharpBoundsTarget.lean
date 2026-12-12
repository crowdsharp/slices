import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cl/b59-class-equation-a5/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Class Equation of `A_5`:
    `1 + 12 + 12 + 15 + 20 = |A_5| = 60` across `5 ≥ C` conjugacy classes. -/
def target_pred (C : ℝ) : Prop :=
  ∃ c : Fin 5 → ℕ,
    (∑ i : Fin 5, c i = Fintype.card (alternatingGroup (Fin 5))) ∧
    c 0 = 1 ∧ c 1 = 12 ∧ c 2 = 12 ∧ c 3 = 15 ∧ c 4 = 20 ∧
    C ≤ (Fintype.card (Fin 5) : ℝ)

theorem target_bound : target_pred (5) := by
  refine ⟨![1,12,12,15,20], ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · rw [card_alternatingGroup]
    norm_num [Fin.sum_univ_succ, Nat.factorial]
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
