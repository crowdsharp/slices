import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under nu/b56-numerical-radius-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Numerical Radius Upper Bound:
    `|x^T A x| ≤ C · ‖A‖_F · ‖x‖²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    |∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j| ≤
      C * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) * (∑ i : Fin n, (x i) ^ 2)

theorem target_bound : target_pred (1) := by
  intro n A x
  rw [one_mul]
  have he :
      (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) =
       ∑ k : Fin n × Fin n, A k.1 k.2 * (x k.1 * x k.2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun k => A k.1 k.2) (fun k => x k.1 * x k.2)
  have hx : (∑ k : Fin n × Fin n, (x k.1 * x k.2) ^ 2) = (∑ i : Fin n, (x i) ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  have ha : 0 ≤ ∑ k : Fin n × Fin n, (A k.1 k.2)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hxx : 0 ≤ ∑ i : Fin n, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [he]
  calc
    _ ≤ Real.sqrt ((∑ k : Fin n × Fin n, (A k.1 k.2)^2) * (∑ k : Fin n × Fin n, (x k.1 * x k.2)^2)) :=
      Real.abs_le_sqrt hc
    _ = _ := by rw [hx, Real.sqrt_mul ha, Real.sqrt_sq hxx, Fintype.sum_prod_type]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
