module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b54-bipartite-2color-even/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `χ(C_6) ≤ C` (exact `2`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (k : ℕ) (col : ZMod 6 → Fin k), (k : ℝ) ≤ C ∧ ∀ i : ZMod 6, col i ≠ col (i + 1)

theorem target_bound : target_pred (2) := by
  unfold target_pred
  let col (i : ZMod 6) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  exact ⟨2, col, by norm_num, by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
