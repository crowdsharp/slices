module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/we/b56-weyl-rayleigh-perturb/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Weyl Rayleigh Perturbation:
    for any unit vector `x`, `|x^T (A + E) x - x^T A x| ≤ C · ‖E‖_F` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A E : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    (∑ i : Fin n, (x i) ^ 2) = 1 →
    |(∑ i : Fin n, ∑ j : Fin n, x i * (A i j + E i j) * x j) -
     (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j)| ≤
      C * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (E i j) ^ 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n A E x hx
  have hx2 : (∑ i : Fin n, ∑ j : Fin n, (x i * x j)^2) = 1 := by
    simp only [mul_pow, ← Finset.mul_sum, hx, mul_one]
  have hc (M : Matrix (Fin n) (Fin n) ℝ) :
      |∑ i : Fin n, ∑ j : Fin n, (x i * x j) * M i j| ≤
        Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j)^2) := by
    apply Real.le_sqrt_of_sq_le
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => x p.1 * x p.2) (fun p => M p.1 p.2)
    simpa only [Fintype.sum_prod_type, hx2, one_mul, sq_abs] using hs
  have he : (∑ i : Fin n, ∑ j : Fin n, x i * (A i j + E i j) * x j) -
      (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) =
        ∑ i : Fin n, ∑ j : Fin n, (x i * x j) * E i j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, one_mul]
  exact hc E

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
