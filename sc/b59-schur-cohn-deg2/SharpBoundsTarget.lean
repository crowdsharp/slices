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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/b59-schur-cohn-deg2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Schur–Cohn Stability (degree 2):
    if real roots `r1, r2` satisfy `|r1| ≤ 1, |r2| ≤ 1`, then `|r1 + r2| ≤ C · (1 + r1 r2)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r1 r2 : ℝ, |r1| ≤ 1 → |r2| ≤ 1 → |r1 + r2| ≤ C * (1 + r1 * r2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro x y hx hy
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  have hlo : 0 ≤ (1 + x) * (1 + y) := mul_nonneg (by linarith) (by linarith)
  have hhi : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  simp only [one_mul]
  exact abs_le.mpr ⟨by nlinarith only [hlo], by nlinarith only [hhi]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
