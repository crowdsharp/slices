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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sr/b51-srg-schlafli-27-16-10-8/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Strongly Regular Graph `srg(27, 16, 10, 8)` existence (`C ≤ 27`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (27 : ℝ) ∧
  ∃ adj : Fin 27 → Fin 27 → Bool,
    (∀ u : Fin 27, adj u u = false) ∧
    (∀ u v : Fin 27, adj u v = adj v u) ∧
    (∀ u : Fin 27, (Finset.univ.filter (fun v : Fin 27 => adj u v = true)).card = 16) ∧
    (∀ u v : Fin 27, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w : Fin 27 => adj u w = true ∧ adj v w = true)).card = 10) ∧
    (∀ u v : Fin 27, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w : Fin 27 => adj u w = true ∧ adj v w = true)).card = 8)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (27) := by
  unfold target_pred
  let masks : Fin 27 → ℕ := ![134086782, 132243645, 119394619, 81506871, 45577263, 24049695, 134090625, 132247362, 119398084, 81509832, 45579216, 24049632, 2092860, 14933690, 52805046, 88701870, 110163870, 16531065, 54156661, 89561965, 110040925, 63335667, 95070955, 108209883, 107792871, 95765975, 64586703]
  let adj (i j : Fin 27) := (masks i).testBit j.val
  refine ⟨by norm_num, adj, by decide, by decide, by decide, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
