module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/no/b68-norm-equiv-l2-l1-rn/ (exclude .lake/) -/


namespace SharpBounds

/-- Universal `ℓ¹ ↪ ℓ²` embedding: `√(∑ x_i^2) ≤ C * ∑ |x_i|` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (x : Fin n → ℝ),
    Real.sqrt (∑ i : Fin n, (x i) ^ 2) ≤ C * ∑ i : Fin n, |x i|

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n x
  rw [one_mul, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg (fun i _ => abs_nonneg (x i)), ?_⟩
  simpa only [sq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => |x i|) (fun i _ => abs_nonneg (x i)))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
