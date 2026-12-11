import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ti/b54-tictactoe-3x3-draw/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 3×3 Tic-Tac-Toe Draw Board (`C ≤ 5` X's and 4 O's with no 3-in-a-row). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ B : Fin 3 → Fin 3 → Bool,
    C ≤ ((Finset.univ.filter (fun p : Fin 3 × Fin 3 => B p.1 p.2 = true)).card : ℝ) ∧
    (Finset.univ.filter (fun p : Fin 3 × Fin 3 => B p.1 p.2 = true)).card ≤ 5 ∧
    (∀ r : Fin 3, ¬ (B r 0 = B r 1 ∧ B r 1 = B r 2)) ∧
    (∀ c : Fin 3, ¬ (B 0 c = B 1 c ∧ B 1 c = B 2 c)) ∧
    ¬ (B 0 0 = B 1 1 ∧ B 1 1 = B 2 2) ∧
    ¬ (B 0 2 = B 1 1 ∧ B 1 1 = B 2 0)

theorem target_bound : target_pred (5) := by
  let B : Fin 3 → Fin 3 → Bool := ![![true,false,true],![true,false,false],![false,true,true]]
  refine ⟨B, ?_, by decide, by decide, by decide, by decide, by decide⟩
  have h : (Finset.univ.filter (fun p : Fin 3 × Fin 3 => B p.1 p.2 = true)).card = 5 := by decide
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
