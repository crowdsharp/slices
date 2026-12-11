/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_wang_degree2_jacobian_injectivity/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Wang's All-Dimension Quadratic Jacobian Injectivity Theorem (deg F ≤ 2 ∧ det J F ≠ 0 ⟹ Injective) (`lemma-wang-degree2-jacobian-injectivity`): Proves Stuart Wang's (1980) degree-2 Jacobian theorem across all dimensions n ≥ 1 via the exact midpoint Taylor identity F(m + h) − F(m − h) = 2 · J F(m) · h. -/
def lemma_wang_degree2_jacobian_injectivity_spec : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (Q : Fin n → Fin n → Fin n → ℝ),
    (∀ i j k : Fin n, Q i j k = Q i k j) →
    (∀ m : Fin n → ℝ,
      Matrix.det (fun i k : Fin n => L i k + 2 * ∑ j : Fin n, Q i j k * m j) ≠ 0) →
    Function.Injective (fun (x : Fin n → ℝ) (i : Fin n) =>
      c i + (∑ j : Fin n, L i j * x j) + (∑ j : Fin n, ∑ k : Fin n, Q i j k * x j * x k))

open scoped Matrix

theorem target_lemma : lemma_wang_degree2_jacobian_injectivity_spec := by
  intro n c L Q hsym hdet x y hF
  let m (j : Fin n) := (x j+y j)/2
  let h (j : Fin n) := x j-y j
  let J : Matrix (Fin n) (Fin n) ℝ := fun i k =>
    L i k + 2*∑ j, Q i j k*m j
  have hL (i : Fin n) : (∑ j, L i j*x j)-(∑ j, L i j*y j) = ∑ j, L i j*h j := by
    simp only [h,mul_sub,Finset.sum_sub_distrib]
  have hswap (i : Fin n) :
      (∑ j, ∑ k, Q i j k*h j*m k) = ∑ j, ∑ k, Q i j k*m j*h k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [hsym i k j]
    ring
  have hQ (i : Fin n) :
      (∑ j, ∑ k, Q i j k*x j*x k)-(∑ j, ∑ k, Q i j k*y j*y k) =
        2*(∑ j, ∑ k, Q i j k*m j*h k) := by
    calc
      _ = ∑ j, ∑ k, (Q i j k*x j*x k - Q i j k*y j*y k) := by
        simp only [Finset.sum_sub_distrib]
      _ = ∑ j, ∑ k, (Q i j k*m j*h k + Q i j k*h j*m k) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        dsimp [m,h]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib,hswap]; ring
  have hJ (i : Fin n) : (J *ᵥ h) i = (∑ j, L i j*h j)+2*(∑ j, ∑ k, Q i j k*m j*h k) := by
    change (∑ k, (L i k+2*(∑ j, Q i j k*m j))*h k) = _
    rw [show (∑ j, ∑ k, Q i j k*m j*h k) = ∑ k, ∑ j, Q i j k*m j*h k
      from Finset.sum_comm]
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  have hz : J *ᵥ h = J *ᵥ (0 : Fin n → ℝ) := by
    funext i
    have hh := congrFun hF i
    change c i+(∑ j, L i j*x j)+(∑ j, ∑ k, Q i j k*x j*x k) =
        c i+(∑ j, L i j*y j)+(∑ j, ∑ k, Q i j k*y j*y k) at hh
    rw [Matrix.mulVec_zero,hJ,Pi.zero_apply]
    linarith only [hh,hL i,hQ i]
  have h0 : h=0 := Matrix.mulVec_injective_of_det_ne_zero (hdet m) hz
  funext j
  exact sub_eq_zero.mp (congrFun h0 j)

#print axioms target_lemma

end CrowdSharp.Lemmas
