module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b59-discriminant-cubic-real/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Depressed Cubic Real-Root Discriminant:
    if `r1 + r2 + r3 = 0`, `p = r1 r2 + r2 r3 + r3 r1`, `q = -r1 r2 r3`, then `C · q² ≤ -p³` (exact `C = 27/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r1 r2 r3 : ℝ, r1 + r2 + r3 = 0 →
    let p := r1 * r2 + r2 * r3 + r3 * r1
    let q := -(r1 * r2 * r3)
    C * q ^ 2 ≤ -(p ^ 3)

theorem target_bound : target_pred (27 / 4) := by
  unfold target_pred
  intro x y z h
  have hz : z = -(x + y) := by linarith
  subst z
  dsimp only
  have hn : 0 ≤ (x - y) ^ 2 * (x - (-(x + y))) ^ 2 * (y - (-(x + y))) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  nlinarith only [hn]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
