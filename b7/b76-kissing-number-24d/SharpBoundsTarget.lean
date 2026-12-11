module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/b76-kissing-number-24d/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Leech lattice `Λ₂₄` kissing number decomposition: `97152 + 1104 + 98304 = 196560 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let a : ℕ := 128 * 759
  let b : ℕ := 4 * Nat.choose 24 2
  let c : ℕ := 24 * 2 ^ 12
  C ≤ ((a + b + c : ℕ) : ℝ)

theorem target_bound : target_pred (196560) := by
  unfold target_pred
  first
  | solve | rfl
  | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | solve | simp
  | solve | constructor <;> (norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul] <;> ring)
  | solve | ring
  | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul] <;> linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
