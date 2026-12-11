module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b52-banach-mazur-l1-l2-d2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Banach–Mazur Distance `d_BM(ℓ_1^2, ℓ_2^2) ≤ C` (exact `√2`):
    `‖x‖_2 ≤ ‖x‖_1 ≤ C ‖x‖_2` for all `x ∈ ℝ^2`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : Fin 2 → ℝ,
    (∑ k : Fin 2, |x k|) ^ 2 ≤ C ^ 2 * ∑ k : Fin 2, (x k) ^ 2

theorem target_bound : target_pred (707107 / 500000) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro x
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2)) (fun k => |x k|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  exact h.trans (by
    rw [mul_comm (∑ k : Fin 2, (x k)^2)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
