/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-gauss-legendre-quadrature-2n1-exactness`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-gauss-legendre-quadrature-2n1-exactness/ (exclude .lake/) -/

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory
open scoped Polynomial

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Gauss–Legendre Quadrature Degree-(2n − 1) Exactness & Weight Positivity Theorem (`summit-gauss-legendre-quadrature-2n1-exactness`):
    Carl Friedrich Gauss (1814) & Carl Gustav Jacob Jacobi (1826) proved that placing n quadrature nodes at the roots x₁ < … < x_n ∈ (−1, 1) of the n-th Legendre polynomial P_n(x) integrates EVERY polynomial f of degree ≤ 2n − 1 (twice the parameter count minus 1!) with ZERO error, all positive weights w_i > 0 summing to 2, and no n-node rule can ever be exact at degree 2n!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-gauss-legendre-quadrature-2n1-exactness/`. -/
def target_conjecture : Prop :=
  -- (A) Exactness mechanism: if P_n is monic of degree n, orthogonal to all deg < n, with distinct roots x_1..x_n
  -- and Lagrange-exact weights w_1..w_n (exact on deg < n), then the rule is exact on ALL deg <= 2*n - 1 AND all w_i >= 0!
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (Pn : Polynomial ℝ) (x w : Fin n → ℝ),
      Pn.Monic → Pn.natDegree = n →
      Function.Injective x →
      (∀ i : Fin n, Pn.eval (x i) = 0) →
      (∀ q : Polynomial ℝ, q.natDegree < n → ∫ t in (-1 : ℝ)..1, (q * Pn).eval t = 0) →
      (∀ r : Polynomial ℝ, r.natDegree < n → ∫ t in (-1 : ℝ)..1, r.eval t = ∑ i : Fin n, w i * r.eval (x i)) →
      (∀ f : Polynomial ℝ, f.natDegree ≤ 2 * n - 1 →
        ∫ t in (-1 : ℝ)..1, f.eval t = ∑ i : Fin n, w i * f.eval (x i)) ∧
      (∀ i : Fin n, 0 ≤ w i)

theorem target_theorem : target_conjecture := by
  classical
  intro n hn Pn x w hmon hdegree hx hroot horth hsmall
  have hunit : Pn ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdegree
    omega
  have exactness (f : Polynomial ℝ) (hf : f.natDegree ≤ 2 * n - 1) :
      ∫ t in (-1 : ℝ)..1, f.eval t = ∑ i : Fin n, w i * f.eval (x i) := by
    let q := f /ₘ Pn
    let r := f %ₘ Pn
    have hr : r.natDegree < n := hdegree ▸ Polynomial.natDegree_modByMonic_lt f hmon hunit
    have hq : q.natDegree < n := by
      dsimp only [q]
      rw [Polynomial.natDegree_divByMonic f hmon, hdegree]
      omega
    have decomp : r + q * Pn = f := by
      simpa [r, q, mul_comm] using Polynomial.modByMonic_add_div f Pn
    have hqInt : IntervalIntegrable (fun t => (q * Pn).eval t) volume (-1) 1 :=
      (q * Pn).continuous.intervalIntegrable _ _
    have hrInt : IntervalIntegrable (fun t => r.eval t) volume (-1) 1 :=
      r.continuous.intervalIntegrable _ _
    rw [← decomp]
    simp only [Polynomial.eval_add]
    rw [intervalIntegral.integral_add hrInt hqInt, horth q hq, add_zero, hsmall r hr]
    simp only [Polynomial.eval_mul, hroot, mul_zero, add_zero]
  refine ⟨exactness, ?_⟩
  intro i
  let l : Polynomial ℝ := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x j))
  have hl : l.natDegree ≤ n - 1 := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    simp [Polynomial.natDegree_X_sub_C, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hl₂ : (l ^ 2).natDegree ≤ 2 * n - 1 := by
    rw [Polynomial.natDegree_pow]
    omega
  have hlself : l.eval (x i) ≠ 0 := by
    dsimp only [l]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr
      (fun h => (Finset.mem_erase.mp hj).1 (hx h).symm))
  have hlother (j : Fin n) (hj : j ≠ i) : l.eval (x j) = 0 := by
    dsimp only [l]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) (sub_self (x j))
  have hsum := exactness (l ^ 2) hl₂
  simp only [Polynomial.eval_pow] at hsum
  rw [Fintype.sum_eq_single i (fun j hj => by simp [hlother j hj])] at hsum
  have hpos : 0 < (l.eval (x i)) ^ 2 := by positivity
  have hnonneg : 0 ≤ ∫ t in (-1 : ℝ)..1, (l.eval t) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun t => sq_nonneg _)
  rw [hsum] at hnonneg
  exact nonneg_of_mul_nonneg_left hnonneg hpos

end SharpBounds

#print axioms SharpBounds.target_theorem
