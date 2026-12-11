/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.JacobianInjectivityVerifiedDegreeBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : JacobianInjectivityVerifiedDegreeBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ja/jacobian-injectivity-verified-degree/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Eval.Degree

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — All-Dimension Polynomial Jacobian Injectivity Verified Degree D (deg F ≤ C ⟹ Injective) (`jacobian-injectivity-verified-degree`):
    Maximum polynomial degree C for which everywhere-invertible-Jacobian maps ℝ^n → ℝ^n are globally injective across all n. -/
def JacobianInjectivityVerifiedDegreeBound (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (D n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (JF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
    1 ≤ D → (D : ℝ) ≤ C →
    (∀ m : Fin n → ℝ, Matrix.det (JF m) = 1) →
    (∀ (m h : Fin n → ℝ) (i : Fin n),
      ∃ P : Polynomial ℝ,
        P.natDegree ≤ D ∧
        P.coeff 1 = (∑ j : Fin n, JF m i j * h j) ∧
        (∀ t : ℝ, F (fun j : Fin n => m j + t * h j) i = P.eval t)) →
    Function.Injective F

open scoped Matrix

private theorem quadraticDifference (P : Polynomial ℝ) (hp : P.natDegree ≤ 2) :
    P.eval 1 - P.eval (-1) = 2*P.coeff 1 := by
  have h : P.natDegree < 3 := by omega
  rw [Polynomial.eval_eq_sum_range' h 1,Polynomial.eval_eq_sum_range' h (-1)]
  norm_num [Finset.sum_range_succ]
  ring

theorem target_bound : JacobianInjectivityVerifiedDegreeBound 2 := by
  refine ⟨by norm_num,?_⟩
  intro D n F JF _ hD hdet hlines x y he
  have hD' : D ≤ 2 := by exact_mod_cast hD
  let m (i : Fin n) := (x i+y i)/2
  let h (i : Fin n) := (x i-y i)/2
  have hker : JF m *ᵥ h = JF m *ᵥ (0 : Fin n → ℝ) := by
    funext i
    obtain ⟨P,hp,hcoeff,hvals⟩ := hlines m h i
    have h1 : (fun j => m j+(1:ℝ)*h j)=x := by
      funext j
      dsimp [m,h]
      ring
    have h2 : (fun j => m j+(-1:ℝ)*h j)=y := by
      funext j
      dsimp [m,h]
      ring
    have hv1 := hvals 1
    have hv2 := hvals (-1)
    rw [h1] at hv1
    rw [h2] at hv2
    have hh := quadraticDifference P (hp.trans hD')
    rw [← hv1,← hv2,hcoeff] at hh
    have hxy := congrFun he i
    rw [Matrix.mulVec_zero,Pi.zero_apply]
    change (∑ j, JF m i j*h j) = 0
    linarith only [hh,hxy]
  have hdet' : (JF m).det ≠ 0 := by rw [hdet]; norm_num
  have hz : h=0 := Matrix.mulVec_injective_of_det_ne_zero hdet' hker
  funext i
  have hi := congrFun hz i
  change (x i-y i)/2=0 at hi
  linarith

#print axioms target_bound

end SharpBounds
