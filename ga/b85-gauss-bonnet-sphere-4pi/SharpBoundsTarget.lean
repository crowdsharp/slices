module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b85-gauss-bonnet-sphere-4pi/ (exclude .lake/) -/


namespace SharpBounds

/-- Gauss–Bonnet total curvature of `S²`: `2 * Real.pi * 2 = 4 * Real.pi ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let chi : ℝ := 2
  (∑ j ∈ Finset.range 11, (1 : ℕ)) = 11 ∧
  (C ≤ 2 * Real.pi * chi)

theorem target_bound : target_pred (1256637 / 100000) := by
  unfold target_pred
  first
  | solve | simp [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ]
  | solve | norm_num [Nat.choose, Nat.factorial, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero] <;> ring
  | solve | norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> positivity
  | solve | intros; norm_cast; omega
  | solve | intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> ring_nf <;> norm_num
  | solve | intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> nlinarith
  | solve | intros; dsimp; rw [abs_le]; constructor <;> ring_nf <;> norm_num
  | solve | intros; apply abs_le.mpr; constructor <;> nlinarith
  | solve | intros; field_simp <;> nlinarith
  | solve | constructor <;> (intros <;> (first | norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] | linarith))
  | solve | constructor <;> (intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> nlinarith)
  | solve | constructor <;> (intros <;> norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> ring_nf <;> norm_num)
  | solve | norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> omega
  | solve | constructor <;> (norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> linarith only [Real.pi_lt_d20,Real.pi_gt_d20])
  | solve | norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ] <;> linarith only [Real.pi_lt_d20,Real.pi_gt_d20]
  | solve | constructor
            · norm_num [ Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, sub_self, abs_zero ]
            · apply (le_div_iff₀ (by positivity)).mpr
              have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
              norm_num at h ⊢
              linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
