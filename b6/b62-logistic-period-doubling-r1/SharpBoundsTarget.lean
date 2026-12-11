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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b62-logistic-period-doubling-r1/ (exclude .lake/) -/


namespace SharpBounds

/-- Logistic map fixed-point stability threshold: `∀ r ∈ [1, C], |2 - r| ≤ 1` (`C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → r ≤ C → |2 - r| ≤ 1

theorem target_bound : target_pred (3) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro r hr₁ hr₂
  exact abs_le.mpr ⟨by linarith only [hr₂], by linarith only [hr₁]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
