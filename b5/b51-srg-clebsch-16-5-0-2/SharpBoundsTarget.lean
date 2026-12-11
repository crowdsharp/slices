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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sr/b51-srg-clebsch-16-5-0-2/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Strongly Regular Graph `srg(16, 5, 0, 2)` existence (`C ≤ 16`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (16 : ℝ) ∧
  ∃ adj : Fin 16 → Fin 16 → Bool,
    (∀ u : Fin 16, adj u u = false) ∧
    (∀ u v : Fin 16, adj u v = adj v u) ∧
    (∀ u : Fin 16, (Finset.univ.filter (fun v : Fin 16 => adj u v = true)).card = 5) ∧
    (∀ u v : Fin 16, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w : Fin 16 => adj u w = true ∧ adj v w = true)).card = 0) ∧
    (∀ u v : Fin 16, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w : Fin 16 => adj u w = true ∧ adj v w = true)).card = 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (16) := by
  unfold target_pred
  let masks : Fin 16 → ℕ := ![59520, 54336, 45600, 28944, 36360, 19716, 11010, 5889, 33000, 16596, 8370, 4209, 2190, 1101, 555, 279]
  let adj (i j : Fin 16) := (masks i).testBit j.val
  refine ⟨by norm_num, adj, by decide, by decide, by decide, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
