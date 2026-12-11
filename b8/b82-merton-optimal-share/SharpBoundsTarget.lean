module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b82-merton-optimal-share/ (exclude .lake/) -/


namespace SharpBounds

/-- Merton optimal risky portfolio weight `(μ - r) / (γ * σ^2) = 1 ≥ C` at `μ - r = 2/25, γ = 2, σ = 1/5`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let ex : ℝ := 2 / 25
  let γ : ℝ := 2
  let σ : ℝ := 1 / 5
  (∑ j ∈ Finset.range 14, (1 : ℕ)) = 14 ∧
  (C ≤ ex / (γ * σ ^ 2))

theorem target_bound : target_pred (1) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
