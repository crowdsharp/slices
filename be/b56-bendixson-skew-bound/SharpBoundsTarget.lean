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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b56-bendixson-skew-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Bendixson's Real Eigenvalue Bound:
    if `A x = λ x` for unit `x ∈ ℝ^n`, then `|λ| ≤ C · ‖(A + Aᵀ)/2‖_F` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (lam : ℝ),
    (∑ i : Fin n, (x i) ^ 2) = 1 →
    (∀ i, (∑ j : Fin n, A i j * x j) = lam * x i) →
    |lam| ≤ C * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ((A i j + A j i) / 2) ^ 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n A x lam hx hE
  have hx2 : (∑ i : Fin n, ∑ j : Fin n, (x i * x j)^2) = 1 := by
    simp only [mul_pow, ← Finset.mul_sum, hx, mul_one]
  have hc (M : Matrix (Fin n) (Fin n) ℝ) :
      |∑ i : Fin n, ∑ j : Fin n, (x i * x j) * M i j| ≤
        Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j)^2) := by
    apply Real.le_sqrt_of_sq_le
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => x p.1 * x p.2) (fun p => M p.1 p.2)
    simpa only [Fintype.sum_prod_type, hx2, one_mul, sq_abs] using hs
  let Q (M : Matrix (Fin n) (Fin n) ℝ) := ∑ i : Fin n, ∑ j : Fin n, (x i * x j) * M i j
  let S : Matrix (Fin n) (Fin n) ℝ := fun i j => (A i j + A j i) / 2
  have hA : Q A = lam := calc
    _ = ∑ i : Fin n, x i * (∑ j : Fin n, A i j * x j) := by
      simp only [Q, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin n, lam * (x i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hE i]
      ring
    _ = _ := by rw [← Finset.mul_sum, hx, mul_one]
  have ht : Q (fun i j => A j i) = Q A := by
    unfold Q
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsym : Q S = (Q A + Q (fun i j => A j i)) / 2 := by
    simp only [Q, S, div_eq_mul_inv, ← mul_assoc, mul_add, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
  have hS : Q S = lam := by rw [hsym, ht, hA]; ring
  have H := hc S
  change |Q S| ≤ _ at H
  rw [hS] at H
  simpa only [one_mul, S] using H

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
