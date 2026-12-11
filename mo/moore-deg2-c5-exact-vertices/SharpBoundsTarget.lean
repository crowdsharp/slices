import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MooreDeg2C5ExactVerticesBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MooreDeg2C5ExactVerticesBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/moore-deg2-c5-exact-vertices/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Degree-2 Diameter-2 Moore Graph Maximum Order (n = C = 5 on C₅) (`moore-deg2-c5-exact-vertices`):
    Exact realizable vertex count C = 5 for 2-regular graphs of diameter at most 2. -/
def MooreDeg2C5ExactVerticesBound (C : ℝ) : Prop :=
  C ≤ 5 ∧
  ∃ (n : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ n ∧ C ≤ (n : ℝ) ∧
    (∀ u : Fin n, adj u u = false) ∧
    (∀ u v : Fin n, adj u v = adj v u) ∧
    (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card = 2) ∧
    (∀ u v : Fin n, u = v ∨ adj u v = true ∨ ∃ w : Fin n, adj u w = true ∧ adj w v = true)

private def pentagon_adj (u v : Fin 5) : Bool := decide (u + 1 = v ∨ v + 1 = u)

theorem target_bound : MooreDeg2C5ExactVerticesBound (5) := by
  refine ⟨le_rfl, 5, pentagon_adj, by decide, by norm_num, ?_, ?_, ?_, ?_⟩ <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
