module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b66-fermat-curve-f5-points/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact affine point count of `x³ + y³ = 1` over `ZMod 5` (`C = 5`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℕ := 5
  C ≤ (((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter (fun pt => pt.1 ^ 3 + pt.2 ^ 3 = 1)).card : ℝ)

theorem target_bound : target_pred (5) := by
  unfold target_pred
  first
  | solve | rfl
  | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | solve | simp
  | solve | constructor <;> (norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul] <;> ring)
  | solve | ring
  | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul] <;> linarith

end SharpBounds

#print axioms SharpBounds.target_bound
