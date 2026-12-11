import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Insert
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under nq/b54-nqueens-n6-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `6`-Queens Solution Count `Q(6) ≥ C`:
    existence of `≥ C` distinct valid placements `f : Fin 6 → Fin 6` with no two queens on the same
    column or diagonal. -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (Fin 6 → Fin 6),
    C ≤ (S.card : ℝ) ∧
    ∀ f ∈ S, ∀ i j : Fin 6, i ≠ j →
      f i ≠ f j ∧ Int.natAbs ((f i).1 - (f j).1 : ℤ) ≠ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))

theorem target_bound : target_pred (4) := by
  let S : Finset (Fin 6 → Fin 6) := {![1, 3, 5, 0, 2, 4], ![2, 5, 1, 4, 0, 3], ![3, 0, 4, 1, 5, 2], ![4, 2, 0, 5, 3, 1]}
  have hcard : S.card = 4 := by decide
  refine ⟨S, by rw [hcard]; norm_num, ?_⟩
  simp only [S, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  repeat' apply And.intro <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
