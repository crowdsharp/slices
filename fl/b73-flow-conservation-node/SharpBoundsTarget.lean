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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fl/b73-flow-conservation-node/ (exclude .lake/) -/


namespace SharpBounds

/-- Internal node flow conservation `f1 + f2 = f3 + f4 → |(f1 + f2) - (f3 + f4)| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ f1 f2 f3 f4 : ℝ, f1 + f2 = f3 + f4 → |(f1 + f2) - (f3 + f4)| ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro f₁ f₂ f₃ f₄ h
  simp only [h,sub_self,abs_zero,le_refl]

end SharpBounds

#print axioms SharpBounds.target_bound
