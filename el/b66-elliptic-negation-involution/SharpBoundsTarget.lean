module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/el/b66-elliptic-negation-involution/ (exclude .lake/) -/


namespace SharpBounds

/-- Elliptic curve point negation involution `|-(-y) - y| ≤ C` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ (W : WeierstrassCurve ℚ) (P : W.toAffine.Point),
    -(-P) = P ∧ ∀ x y : ℝ, y ^ 2 = x ^ 3 - x → |(-(-y)) - y| ≤ C

theorem target_bound : target_pred (0) := by
  refine ⟨by norm_num, ?_⟩
  intro W P
  refine ⟨neg_neg P, ?_⟩
  intro a b _
  simp only [neg_neg,sub_self,abs_zero,le_rfl]

end SharpBounds

#print axioms SharpBounds.target_bound
