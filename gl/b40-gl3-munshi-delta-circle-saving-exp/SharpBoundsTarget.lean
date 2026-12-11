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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gl/b40-gl3-munshi-delta-circle-saving-exp/ (exclude .lake/) -/


namespace SharpBounds

/-- GL₃ Degree-3 Phragmén–Lindelöf Critical-Strip Convexity Slope 3(1 − σ)/2 at σ = 1/2 ≤ C (`sup_{1/2 <= sigma <= 1} (3 * (1 - sigma) / 2) <= C  (convexity 3/4 = 0.75 -> Munshi 11/16 -> Lindelof 0)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ σ : ℝ, (1 : ℝ) / 2 ≤ σ ∧ σ ≤ 1 → (3 : ℝ) * (1 - σ) / 2 ≤ C

theorem target_bound : target_pred (4 / 5) := by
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

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
