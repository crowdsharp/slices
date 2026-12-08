module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bu/b70-burnside-irrep-s3/ (exclude .lake/) -/


namespace SharpBounds

/-- Burnside–Wedderburn irrep sum-of-squares for `S₃`: `1^2 + 1^2 + 2^2 = |S₃| ≥ C` (`C = 6`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 3
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  (1 ^ 2 + 1 ^ 2 + 2 ^ 2 = Nat.factorial n ∧ C ≤ (Nat.factorial n : ℝ))

theorem target_bound : target_pred (6) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
