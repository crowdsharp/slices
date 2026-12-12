import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Schur's Eigenvalue–Frobenius Bound:
    if `v_1, ..., v_m` are orthonormal eigenvectors of `A` with eigenvalues `λ_k`,
    then `∑ λ_k² ≤ C · ∑ i, ∑ j, (A i j)²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → Fin n → ℝ) (lam : Fin m → ℝ),
    (∀ k, (∑ i : Fin n, (v k i) ^ 2) = 1) →
    (∀ k l, k ≠ l → (∑ i : Fin n, v k i * v l i) = 0) →
    (∀ k i, (∑ j : Fin n, A i j * v k j) = lam k * v k i) →
    (∑ k : Fin m, (lam k) ^ 2) ≤ C * ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro n m A v lam hvn hvo hEq
  let e (k : Fin m) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (v k)
  let a (i : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A i)
  have hie (k l) : inner ℝ (e k) (e l) = ∑ j : Fin n, v k j*v l j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun j _ => Real.inner_apply _ _)
  have horth : Orthonormal ℝ e := by
    apply orthonormal_iff_ite.mpr
    intro k l
    rw [hie]
    split_ifs with h
    · subst l
      simpa only [pow_two] using hvn k
    · exact hvo k l h
  have hinner (i : Fin n) (k : Fin m) : inner ℝ (e k) (a i) = lam k*v k i := by
    rw [PiLp.inner_apply,← hEq k i]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.inner_apply]
    exact mul_comm _ _
  have hrow (i : Fin n) : (∑ k : Fin m, (lam k*v k i)^2) ≤ ∑ j : Fin n, (A i j)^2 := by
    have hi := horth.sum_inner_products_le (a i) (s := Finset.univ)
    simpa only [hinner,Real.norm_eq_abs,sq_abs,EuclideanSpace.real_norm_sq_eq,a,WithLp.ofLp_toLp] using hi
  rw [one_mul,show (∑ k : Fin m, (lam k)^2) = ∑ i : Fin n, ∑ k : Fin m, (lam k*v k i)^2 by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_pow,← Finset.mul_sum,hvn,mul_one]]
  exact Finset.sum_le_sum (fun i _ => hrow i)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
