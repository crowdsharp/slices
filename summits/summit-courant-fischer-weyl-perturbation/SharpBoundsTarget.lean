/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-courant-fischer-weyl-perturbation`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-courant-fischer-weyl-perturbation/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Weyl Symmetric Quadratic-Form Perturbation & Gershgorin Rayleigh Theorem (`summit-courant-fischer-weyl-perturbation`):
    Decomposed into unit-sphere Rayleigh subadditivity (|λ_max(A+E) − λ_max(A)| ≤ ‖E‖_op) + ℓ₁ row-sum Gershgorin quadratic cap + basis-trace sandwich.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-courant-fischer-weyl-perturbation/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (A E : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (M R : ℝ),
    1 ≤ n → 0 ≤ M → 0 ≤ R →
    (∀ i j : Fin n, A i j = A j i) →
    (∑ i : Fin n, (u i) ^ 2 = 1) →
    (∑ i : Fin n, (v i) ^ 2 = 1) →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      (∑ i : Fin n, ∑ j : Fin n, x i * (A i j + E i j) * x j) ≤
      (∑ i : Fin n, ∑ j : Fin n, u i * (A i j + E i j) * u j)) →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      (∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j) ≤
      (∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j)) →
    (∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2 = 1) →
      |∑ i : Fin n, ∑ j : Fin n, x i * E i j * x j| ≤ M) →
    (∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ R) →
    |(∑ i : Fin n, ∑ j : Fin n, u i * (A i j + E i j) * u j) -
     (∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j)| ≤ M ∧
    |(∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j)| ≤ R

theorem target_theorem : target_conjecture := by
  intro n A E u v M R hn hM hR hsym hu hv hu_max hv_max hE hrows
  have hadd (x : Fin n → ℝ) :
      (∑ i, ∑ j, x i * (A i j + E i j) * x j) =
        (∑ i, ∑ j, x i * A i j * x j) + (∑ i, ∑ j, x i * E i j * x j) := by
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  have hup := hv_max u hu
  have hlo := hu_max v hv
  have huE := (abs_le.mp (hE u hu)).2
  have hvE := (abs_le.mp (hE v hv)).1
  constructor
  · rw [hadd]
    rw [hadd, hadd] at hlo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · let w (i j : Fin n) := |A i j| * (v i)^2
    have hterm (i j : Fin n) : |v i * A i j * v j| ≤ (w i j + w j i) / 2 := by
      have h : |v i| * |v j| ≤ ((v i)^2 + (v j)^2) / 2 := by
        nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      calc
        |v i * A i j * v j| = |A i j| * (|v i| * |v j|) := by simp only [abs_mul]; ring
        _ ≤ |A i j| * (((v i)^2 + (v j)^2) / 2) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = _ := by simp only [w, hsym j i]; ring
    have hsum : (∑ i, ∑ j, (w i j + w j i) / 2) = ∑ i, ∑ j, w i j := by
      simp_rw [add_div, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i j => w j i)]
      ring
    calc
      |∑ i, ∑ j, v i * A i j * v j| ≤ ∑ i, |∑ j, v i * A i j * v j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |v i * A i j * v j| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, (w i j + w j i) / 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = ∑ i, ∑ j, w i j := hsum
      _ ≤ ∑ i, R * (v i)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [show (∑ j, w i j) = (∑ j, |A i j|) * (v i)^2 by simp [w, Finset.sum_mul]]
        exact mul_le_mul_of_nonneg_right (hrows i) (sq_nonneg _)
      _ = R := by rw [← Finset.mul_sum, hv, mul_one]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
