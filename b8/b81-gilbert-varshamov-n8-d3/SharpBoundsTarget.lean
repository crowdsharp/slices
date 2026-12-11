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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gi/b81-gilbert-varshamov-n8-d3/ (exclude .lake/) -/


namespace SharpBounds

/-- Gilbert–Varshamov existence floor at `n = 8, d = 3`: `2^8 / (C(8,0) + C(8,1) + C(8,2)) = 256 / 37 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 8
  C ≤ ((2 ^ n : ℕ) : ℝ) / ((Nat.choose n 0 + Nat.choose n 1 + Nat.choose n 2 : ℕ) : ℝ)

theorem target_bound : target_pred (256 / 37) := by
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
