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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mu/b59-muirhead-300-111/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Muirhead `(3,0,0) ⪰ (1,1,1)` / 3-Variable AM-GM:
    for all `x, y, z ≥ 0`, `C · x y z ≤ x³ + y³ + z³` (exact `C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → C * x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3

theorem target_bound : target_pred (3) := by
  unfold target_pred
  intro a b c ha hb hc
  have h := add_nonneg (add_nonneg ha hb) hc
  nlinarith only [mul_nonneg h (sq_nonneg (a - b)), mul_nonneg h (sq_nonneg (b - c)),
    mul_nonneg h (sq_nonneg (c - a))]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
