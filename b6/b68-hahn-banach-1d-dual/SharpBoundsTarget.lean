module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b68-hahn-banach-1d-dual/ (exclude .lake/) -/


namespace SharpBounds

/-- `(ℓ¹, ℓ∞)` dual pairing inequality on `Fin n → ℝ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (f x : Fin n → ℝ) (M : ℝ), 0 ≤ M → (∀ i, |f i| ≤ M) →
    |∑ i : Fin n, f i * x i| ≤ C * M * ∑ i : Fin n, |x i|

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n f x M hM hf
  rw [one_mul, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg (x i))))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
