module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hi/b74-hilbert-h3-det/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact 3×3 Hilbert determinant `1/2160 ≥ C` via Cauchy determinant expansion. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j => 1 / ((i.val + j.val + 1 : ℕ) : ℝ))
  C ≤ H.det

theorem target_bound : target_pred (1 / 2160) := by
  unfold target_pred
  first
  | solve | simp [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, sub_self, abs_zero ]
  | solve | norm_num [Nat.choose, Nat.factorial, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, sub_self, abs_zero] <;> ring
  | solve | norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, sub_self, abs_zero ] <;> positivity
  | solve | intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, sub_self, abs_zero ] <;> ring_nf <;> norm_num
  | solve | intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, sub_self, abs_zero ] <;> nlinarith
  | solve | intros; dsimp; rw [abs_le]; constructor <;> ring_nf <;> norm_num
  | solve | intros; apply abs_le.mpr; constructor <;> nlinarith
  | solve | intros; field_simp <;> nlinarith
  | solve | constructor <;> (intros <;> (first | norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, sub_self, abs_zero ] | linarith))
  | solve | constructor <;> (intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, sub_self, abs_zero ] <;> nlinarith)
  | solve | constructor <;> (intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, sub_self, abs_zero ] <;> ring_nf <;> norm_num)
  | solve | norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_one, one_mul, sub_self, abs_zero ] <;> omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
