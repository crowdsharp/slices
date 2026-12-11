module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b60-bernoulli-max-skew-third/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum centered third absolute moment of Bernoulli(p) (`C = 1/8`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p * (1 - p) * (p ^ 2 + (1 - p) ^ 2) ≤ C

theorem target_bound : target_pred (1 / 8) := by
  unfold target_pred
  intro p _ _
  nlinarith only [sq_nonneg (p*(1-p)-(1/4 : ℝ))]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
