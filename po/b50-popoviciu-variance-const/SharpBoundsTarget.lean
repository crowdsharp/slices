import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

private theorem finite_variance_le_interval_edges {n : ℕ} (x w : Fin n → ℝ) (a b : ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : (∑ i : Fin n, w i) = 1)
    (hx : ∀ i, a ≤ x i ∧ x i ≤ b) :
    let m := ∑ i : Fin n, w i * x i
    (∑ i : Fin n, w i * (x i - m)^2) ≤ (b-m)*(m-a) := by
  let m := ∑ i : Fin n, w i * x i
  have hexpand (z : ℝ) : (∑ i : Fin n, w i * (x i - z)^2) =
      (∑ i : Fin n, w i * (x i)^2) - 2*z*m + z^2 := by
    calc
      _ = ∑ i : Fin n, (w i * (x i)^2 - (2*z)*(w i*x i) + z^2*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
  have hcov : (∑ i : Fin n, w i * (b-x i) * (x i-a)) =
      (b+a)*m - (∑ i : Fin n, w i * (x i)^2) - b*a := by
    calc
      _ = ∑ i : Fin n, ((b+a)*(w i*x i) - w i*(x i)^2 - (b*a)*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
  have hnonneg : 0 ≤ ∑ i : Fin n, w i * (b-x i) * (x i-a) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hw₀ i) (sub_nonneg.mpr (hx i).2))
      (sub_nonneg.mpr (hx i).1))
  change (∑ i : Fin n, w i * (x i - m)^2) ≤ (b-m)*(m-a)
  rw [hexpand m]
  rw [hcov] at hnonneg
  nlinarith

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under po/b50-popoviciu-variance-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Popoviciu's Variance Bound:
    for any finite distribution on `[a, b]`, `Var(X) ≤ C · (b - a)²` (sharp `C = 1/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ) (a b : ℝ),
    a ≤ b → (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i) = 1 →
    (∀ i, a ≤ x i ∧ x i ≤ b) →
    let μ := ∑ i : Fin n, p i * x i
    (∑ i : Fin n, p i * (x i - μ) ^ 2) ≤ C * (b - a) ^ 2

theorem target_bound : target_pred (1/4) := by
  intro n x p a b _ hp hpSum hx
  let m := ∑ i : Fin n, p i * x i
  have hm : (b-m)*(m-a) ≤ (1/4 : ℝ)*(b-a)^2 := by
    nlinarith [sq_nonneg (2*m-a-b)]
  exact (finite_variance_le_interval_edges x p a b hp hpSum hx).trans hm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
