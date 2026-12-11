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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b51-hoffman-ratio-heawood/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for a 14-vertex 3-regular girth-6 graph (Heawood) having independence number `≥ C` (exact 7). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (adj : Fin 14 → Fin 14 → Bool) (S : Finset (Fin 14)),
    (∀ u, adj u u = false) ∧ (∀ u v, adj u v = adj v u) ∧
    (∀ u, (Finset.univ.filter (fun v : Fin 14 => adj u v = true)).card = 3) ∧
    (∀ a b c : Fin 14, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true)) ∧
    C ≤ (S.card : ℝ) ∧ (∀ u ∈ S, ∀ v ∈ S, adj u v = false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (7) := by
  unfold target_pred
  let masks : Fin 14 → ℕ := ![5376, 3200, 9728, 896, 10496, 12416, 6656, 42, 25, 76, 7, 82, 97, 52]
  let adj (i j : Fin 14) := (masks i).testBit j.val
  let S : Finset (Fin 14) := {0, 1, 2, 3, 4, 5, 6}
  refine ⟨adj, S, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · have hS : S.card = 7 := by decide
    rw [hS]
    norm_num
  · intro i
    fin_cases i <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
