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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b59-routh-hurwitz-deg3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Routh–Hurwitz Stability (degree 3):
    if real roots `r1, r2, r3 < 0` give `x³ + a2 x² + a1 x + a0`, then `a0 ≤ C · a1 a2` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r1 r2 r3 : ℝ, r1 < 0 → r2 < 0 → r3 < 0 →
    let a2 := -(r1 + r2 + r3)
    let a1 := r1 * r2 + r2 * r3 + r3 * r1
    let a0 := -(r1 * r2 * r3)
    a0 ≤ C * (a1 * a2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro x y z hx hy hz
  dsimp only
  have hxy := mul_nonneg_of_nonpos_of_nonpos hx.le hy.le
  have hyz := mul_nonneg_of_nonpos_of_nonpos hy.le hz.le
  have hzx := mul_nonneg_of_nonpos_of_nonpos hz.le hx.le
  have h1 : x*y ≤ x*y + y*z + z*x := by linarith
  have h2 : -z ≤ -(x+y+z) := by linarith
  calc
    _ = (x*y)*(-z) := by ring
    _ ≤ (x*y + y*z + z*x) * (-(x+y+z)) := mul_le_mul h1 h2 (by linarith) (by linarith)
    _ = _ := by rw [one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
