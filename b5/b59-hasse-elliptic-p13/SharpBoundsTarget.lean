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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b59-hasse-elliptic-p13/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hasse's Theorem on `y² = x³ + x + 1` over `𝔽_13`:
    `|N_13 - (13 + 1)| ≤ C · √13` (where `N_13 = 1 + |{(x,y) : y² = x³ + x + 1}|`, exact Hasse `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  let pts := 1 + (Finset.univ.filter (fun q : ZMod 13 × ZMod 13 =>
    q.2 ^ 2 = q.1 ^ 3 + q.1 + 1)).card
  |((pts : ℝ) - (13 + 1 : ℝ))| ≤ C * Real.sqrt (13 : ℝ)

theorem target_bound : target_pred (2) := by
  dsimp only [target_pred]
  have hc : (Finset.univ.filter (fun q : ZMod 13 × ZMod 13 => q.2 ^ 2 = q.1 ^ 3 + q.1 + 1)).card = 17 := by decide
  have hs : (4 / 2 : ℝ) ≤ Real.sqrt 13 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  norm_num [hc] <;> linarith only [hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
