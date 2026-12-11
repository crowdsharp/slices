module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b92-least-qnr-mod-103/ (exclude .lake/) -/


namespace SharpBounds

/-- Least Quadratic Nonresidue n(103) ≤ C (Exact 3) (Exact least quadratic nonresidue modulo prime p = 103). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) ≤ C ∧
    ¬∃ x : ZMod 103, x ^ 2 = (a : ZMod 103)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (3) := by
  unfold target_pred
  exact ⟨3, by norm_num, by norm_num, by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
