/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-courant-fischer-weyl-perturbation`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-courant-fischer-weyl-perturbation/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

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

/- @donor: symmetric-matrix-row-quadratic | An absolute row-sum bound controls unit-vector quadratic forms for symmetric matrices. -/
theorem matrix_row_quadratic {n : ℕ} (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (R : ℝ)
    (hA : ∀ i j, A i j = A j i) (hv : ∑ i, (v i)^2 = 1)
    (hR : ∀ i, ∑ j, |A i j| ≤ R) :
    |∑ i, ∑ j, v i*A i j*v j| ≤ R := by
  have hterm (i j : Fin n) : |v i*A i j*v j| ≤ |A i j| * ((v i)^2+(v j)^2)/2 := by
    have h := sq_nonneg (|v i| - |v j|)
    simp only [sub_sq, sq_abs] at h
    simp only [abs_mul]
    have hh : |v i| * |v j| ≤ ((v i)^2+(v j)^2)/2 := by linarith only [h]
    calc
      _ = |A i j| * (|v i| * |v j|) := by ring
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  let Q := ∑ i : Fin n, ∑ j : Fin n, |A i j| * (v i)^2
  have hQ : Q ≤ R := by
    have h (i : Fin n) : (∑ j : Fin n, |A i j| * (v i)^2) ≤ R*(v i)^2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _)
    calc
      _ ≤ ∑ i : Fin n, R*(v i)^2 := Finset.sum_le_sum fun i _ => h i
      _ = _ := by rw [← Finset.mul_sum,hv,mul_one]
  have hflip : (∑ i : Fin n, ∑ j : Fin n, |A i j| * (v j)^2) = Q := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
  calc
    _ ≤ ∑ i : Fin n, |∑ j : Fin n, v i*A i j*v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i*A i j*v j| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| * ((v i)^2+(v j)^2)/2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ((∑ i : Fin n, ∑ j : Fin n, |A i j| * ((v i)^2+(v j)^2))/2) := by
      simp only [Finset.sum_div]
    _ = Q := by
      simp only [mul_add, Finset.sum_add_distrib]
      change (Q + (∑ i : Fin n, ∑ j : Fin n, |A i j| * (v j)^2))/2=Q
      rw [hflip]
      ring
    _ ≤ _ := hQ

example : |∑ i : Fin 1, ∑ j : Fin 1, (1:ℝ)*1*1| ≤ 1 :=
  matrix_row_quadratic (fun _ _ : Fin 1 => 1) (fun _ => 1) 1
    (by simp) (by simp) (by simp)

/- @end_donor -/

theorem target_theorem : target_conjecture := by
  intro n A E u v M R hn hM hR hsym hu hv hup hvp he hr
  let Q := fun (T : Fin n → Fin n → ℝ) (x : Fin n → ℝ) => ∑ i, ∑ j, x i*T i j*x j
  have hsplit (x : Fin n → ℝ) : (∑ i, ∑ j, x i*(A i j+E i j)*x j) = Q A x + Q E x := by
    simp [Q, mul_add, add_mul, Finset.sum_add_distrib]
  have h₁ := hup v hv
  have h₂ := hvp u hu
  have hm₁ := abs_le.mp (he u hu)
  have hm₂ := abs_le.mp (he v hv)
  rw [hsplit,hsplit] at h₁
  change Q A u ≤ Q A v at h₂
  change -M ≤ Q E u ∧ Q E u ≤ M at hm₁
  change -M ≤ Q E v ∧ Q E v ≤ M at hm₂
  constructor
  · rw [hsplit, abs_le]
    change -M ≤ Q A u+Q E u-Q A v ∧ Q A u+Q E u-Q A v ≤ M
    constructor <;> linarith
  · exact matrix_row_quadratic A v R hsym hv hr

#print axioms target_theorem

end SharpBounds
