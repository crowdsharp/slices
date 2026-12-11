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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vi/b59-vieta-root-sum-deg3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Vieta's Cubic Root-Sum Identity:
    if `(x - r1)(x - r2)(x - r3) = x³ + a2 x² + a1 x + a0` for all `x`, then `|r1 + r2 + r3 + a2| ≤ C` (exact `0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r1 r2 r3 a2 a1 a0 : ℝ,
    (∀ x : ℝ, (x - r1) * (x - r2) * (x - r3) = x ^ 3 + a2 * x ^ 2 + a1 * x + a0) →
    |r1 + r2 + r3 + a2| ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro x y z a b c h
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have he : x + y + z + a = 0 := by nlinarith only [h0,h1,hm]
  simp only [he, abs_zero, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
