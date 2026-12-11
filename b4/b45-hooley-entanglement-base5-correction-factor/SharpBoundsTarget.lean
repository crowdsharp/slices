module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b45-hooley-entanglement-base5-correction-factor/ (exclude .lake/) -/


namespace SharpBounds

/-- Hooley Quadratic-Entanglement Multiplier 1 + 1 / (g² − g − 1) at g = 5 ≥ C (Exact 20 / 19) (`1 + 1 / (g^2 - g - 1) at g = 5 >= C  (1 -> sharp 20/19 ≈ 1.0526316)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let g : ℕ := 5
  Nat.Prime g ∧ C ≤ 1 + (1 : ℝ) / ((g * (g - 1) - 1 : ℕ) : ℝ)

theorem target_bound : target_pred (20 / 19) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
