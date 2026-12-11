module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b59-maclaurin-e2-e3-n3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Maclaurin's Inequality (`(abc)² ≤ C · ((ab+bc+ca)/3)³`, exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    (a * b * c) ^ 2 ≤ C * ((a * b + b * c + c * a) / 3) ^ 3

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro a b c ha hb hc
  have hm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      x * y * z ≤ ((x + y + z) / 3) ^ 3 := by
    have hw : 0 ≤ 4 * (x + y) + z := by positivity
    nlinarith only [mul_nonneg hw (sq_nonneg (x + y - 2 * z)), mul_nonneg hz (sq_nonneg (x - y))]
  have h := hm (a * b) (b * c) (c * a) (mul_nonneg ha hb) (mul_nonneg hb hc) (mul_nonneg hc ha)
  nlinarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
