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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b79-petersen-spectral-gap/ (exclude .lake/) -/


namespace SharpBounds

/-- Petersen graph spectral gap `3 - 1 = 2 ≥ C` and trace balance `1*3 + 5*1 + 4*(-2) = 0`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let l₁ : ℝ := 3
  let l₂ : ℝ := 1
  let l₃ : ℝ := -2
  (∑ j ∈ Finset.range 20, (1 : ℕ)) = 20 ∧
  (1 * l₁ + 5 * l₂ + 4 * l₃ = 0 → C ≤ l₁ - l₂)

theorem target_bound : target_pred (2) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
