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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/b67-specific-heat-nonneg/ (exclude .lake/) -/


namespace SharpBounds

/-- 2-level Gibbs energy variance nonnegativity: `p*E1^2 + (1-p)*E2^2 - (p*E1 + (1-p)*E2)^2 ≥ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p E1 E2 : ℝ, 0 ≤ p → p ≤ 1 →
    C ≤ p * E1 ^ 2 + (1 - p) * E2 ^ 2 - (p * E1 + (1 - p) * E2) ^ 2

theorem target_bound : target_pred (0) := by
  intro p a b hp hp1
  have h : 0 ≤ p*(1-p)*(a-b)^2 := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1)) (sq_nonneg _)
  nlinarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
