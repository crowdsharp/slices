module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sr/b51-srg-petersen-10-3-0-1/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Strongly Regular Graph `srg(10, 3, 0, 1)` existence (`C ≤ 10`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (10 : ℝ) ∧
  ∃ adj : Fin 10 → Fin 10 → Bool,
    (∀ u : Fin 10, adj u u = false) ∧
    (∀ u v : Fin 10, adj u v = adj v u) ∧
    (∀ u : Fin 10, (Finset.univ.filter (fun v : Fin 10 => adj u v = true)).card = 3) ∧
    (∀ u v : Fin 10, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w : Fin 10 => adj u w = true ∧ adj v w = true)).card = 0) ∧
    (∀ u v : Fin 10, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w : Fin 10 => adj u w = true ∧ adj v w = true)).card = 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (10) := by
  unfold target_pred
  let masks : Fin 10 → ℕ := ![896, 608, 336, 176, 524, 266, 134, 73, 37, 19]
  let adj (i j : Fin 10) := (masks i).testBit j.val
  refine ⟨by norm_num, adj, by decide, by decide, by decide, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
