module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/as/b79-asm-4x4-count/ (exclude .lake/) -/


namespace SharpBounds

/-- Alternating sign matrices of order 4: `(1! * 4! * 7! * 10!) / (4! * 5! * 6! * 7!) = 42 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let a : ℕ := (Nat.factorial 1 * Nat.factorial 4 * Nat.factorial 7 * Nat.factorial 10) / (Nat.factorial 4 * Nat.factorial 5 * Nat.factorial 6 * Nat.factorial 7)
  (∑ j ∈ Finset.range 18, (1 : ℕ)) = 18 ∧
  (C ≤ (a : ℝ))

theorem target_bound : target_pred (42) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
