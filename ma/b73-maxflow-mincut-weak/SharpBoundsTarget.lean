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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b73-maxflow-mincut-weak/ (exclude .lake/) -/


namespace SharpBounds

/-- Max-flow min-cut weak duality on a 2-edge cut: `0 ≤ f1 ≤ c1 ∧ 0 ≤ f2 ≤ c2 → f1 + f2 ≤ C * (c1 + c2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ f1 f2 c1 c2 : ℝ, 0 ≤ f1 → f1 ≤ c1 → 0 ≤ f2 → f2 ≤ c2 → f1 + f2 ≤ C * (c1 + c2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro f₁ f₂ c₁ c₂ _ h₁ _ h₂
  linarith only [h₁,h₂]

end SharpBounds

#print axioms SharpBounds.target_bound
