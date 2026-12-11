module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/we/b59-weil-legendre-p7/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hasse–Weil Bound on `y² = x³ - x` over `𝔽_7`:
    `|N_7 - 8| ≤ C · √7` (exact Hasse–Weil `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  let pts := 1 + (Finset.univ.filter (fun q : ZMod 7 × ZMod 7 => q.2 ^ 2 = q.1 ^ 3 - q.1)).card
  |((pts : ℝ) - 8)| ≤ C * Real.sqrt 7

theorem target_bound : target_pred (2) := by
  dsimp only [target_pred]
  have hc : (Finset.univ.filter (fun q : ZMod 7 × ZMod 7 => q.2 ^ 2 = q.1 ^ 3 - q.1)).card = 7 := by decide
  have hs : (0 / 2 : ℝ) ≤ Real.sqrt 7 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  norm_num [hc] <;> linarith only [hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
