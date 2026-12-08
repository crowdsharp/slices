module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pl/b66-plucker-relation-gr24/ (exclude .lake/) -/


namespace SharpBounds

/-- Plücker Klein-quadric relation for all `2×4` matrices (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a1 a2 a3 a4 b1 b2 b3 b4 : ℝ,
    let p12 := a1*b2 - a2*b1
    let p34 := a3*b4 - a4*b3
    let p13 := a1*b3 - a3*b1
    let p24 := a2*b4 - a4*b2
    let p14 := a1*b4 - a4*b1
    let p23 := a2*b3 - a3*b2
    |p12 * p34 - p13 * p24 + p14 * p23| ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  first
  | solve | simp [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ]
  | solve | norm_num [Nat.choose, Nat.factorial, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero] <;> ring
  | solve | norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> positivity
  | solve | intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> ring_nf <;> norm_num
  | solve | intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> nlinarith
  | solve | constructor <;> (intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> nlinarith)
  | solve | constructor <;> (intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> ring_nf <;> norm_num)
  | solve | norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> omega

end SharpBounds

#print axioms SharpBounds.target_bound
