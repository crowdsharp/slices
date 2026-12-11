/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-schur-hadamard-psd-entrywise-product`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-schur-hadamard-psd-entrywise-product/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- @donor: gram-entrywise-product-squares | Schur quadratic form as a sum of squares for finite real Gram factors -/
namespace SharpBounds

private theorem gram_entrywise_squares {n r s : ℕ}
    (U : Fin r → Fin n → ℝ) (V : Fin s → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      x i*x j*((∑ p : Fin r, U p i*U p j)*(∑ q : Fin s, V q i*V q j))) =
    ∑ p : Fin r, ∑ q : Fin s, (∑ i : Fin n, x i*U p i*V q i)^2 := by
  let t (i j : Fin n) (p : Fin r) (q : Fin s) :=
    (x i*U p i*V q i)*(x j*U p j*V q j)
  have h1 (i j : Fin n) :
      x i*x j*((∑ p : Fin r, U p i*U p j)*(∑ q : Fin s, V q i*V q j)) =
        ∑ p : Fin r, ∑ q : Fin s, t i j p q := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by dsimp [t]; ring)
  have h2 (p : Fin r) (q : Fin s) :
      (∑ i : Fin n, ∑ j : Fin n, t i j p q) = (∑ i, x i*U p i*V q i)^2 := by
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum ..).symm)
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin r, ∑ q : Fin s, t i j p q := by
      simp only [h1]
    _ = ∑ i : Fin n, ∑ p : Fin r, ∑ j : Fin n, ∑ q : Fin s, t i j p q :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ p : Fin r, ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin s, t i j p q := Finset.sum_comm
    _ = ∑ p : Fin r, ∑ i : Fin n, ∑ q : Fin s, ∑ j : Fin n, t i j p q :=
      Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
    _ = ∑ p : Fin r, ∑ q : Fin s, ∑ i : Fin n, ∑ j : Fin n, t i j p q :=
      Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = _ := by simp only [h2]

example (x : Fin 1 → ℝ) :
    (∑ i : Fin 1, ∑ j : Fin 1, x i*x j*((∑ _ : Fin 1, (1:ℝ)*1)*(∑ _ : Fin 1, (1:ℝ)*1))) =
    (∑ p : Fin 1, ∑ q : Fin 1, (∑ i : Fin 1, x i*1*1)^2) :=
  gram_entrywise_squares (fun _ _ => 1) (fun _ _ => 1) x

end SharpBounds
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Schur's Hadamard Entrywise Product Theorem (Positive Semidefiniteness Closed Under Entrywise Multiplication) (`summit-schur-hadamard-psd-entrywise-product`):
    Issai Schur (1911) proved that if A = U^T U and B = V^T V are real positive-semidefinite n×n matrices, their entrywise Hadamard product (A ∘ B)_{ij} = A_{ij} B_{ij} satisfies x^T (A ∘ B) x = ∑_{p,q} (∑_i x_i U_{pi} V_{qi})² ≥ 0 — the backbone of kernel methods in machine learning!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-schur-hadamard-psd-entrywise-product/`. -/
def target_conjecture : Prop :=
  ∀ {n r s : ℕ} (U : Fin r → Fin n → ℝ) (V : Fin s → Fin n → ℝ) (x : Fin n → ℝ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      x i * x j * ((∑ p : Fin r, U p i * U p j) * (∑ q : Fin s, V q i * V q j))



theorem target_theorem : target_conjecture := by
  intro n r s U V x
  rw [gram_entrywise_squares U V x]
  exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ => sq_nonneg _))

end SharpBounds

#print axioms SharpBounds.target_theorem
