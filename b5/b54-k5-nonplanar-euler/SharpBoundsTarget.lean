module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/k5/b54-k5-nonplanar-euler/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `K_5` edge count `≥ C` (exact `10 > 3·5 - 6 = 9`). -/
def target_pred (C : ℝ) : Prop :=
  2 * C ≤ ((Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2)).card : ℝ)

theorem target_bound : target_pred (10) := by
  unfold target_pred
  have hc : (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2)).card = 20 := by rfl
  norm_num [hc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
