import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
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

end SharpBounds

namespace SharpBounds

theorem target_bound : JacobianInjectivityVerifiedDegreeBound 2.999999999999 := by
  classical
  refine ⟨by norm_num,?_⟩
  intro D n F J hD h2 hdet line x y he
  let m (j : Fin n) := (x j+y j)/2
  let v (j : Fin n) := (x j-y j)/2
  have hx : (fun j => m j + 1 * v j) = x := by ext j; dsimp [m,v]; ring
  have hy : (fun j => m j + (-1) * v j) = y := by ext j; dsimp [m,v]; ring
  have hinj : Function.Injective (J m).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr ((J m).isUnit_iff_isUnit_det.mpr (by rw [hdet]; exact isUnit_one))
  have zero : v = 0 := by
    apply hinj
    rw [Matrix.mulVec_zero]
    ext i
    obtain ⟨P,hP,hc,hline⟩ := line m v i
    have hp : P.natDegree < 3 := by
      have hlt : (D : ℝ) < 3 := lt_of_le_of_lt h2 (by norm_num)
      have hn : D < 3 := by exact_mod_cast hlt
      have hh : D ≤ 2 := by omega
      omega
    have a := hline 1
    have b := hline (-1)
    rw [hx] at a
    rw [hy] at b
    have eqv := (a.symm.trans (congrFun he i)).trans b
    simp only [Polynomial.eval_eq_sum_range' hp,Finset.sum_range_succ,Finset.sum_range_zero] at eqv
    norm_num at eqv
    change (∑ j,J m i j * v j) = 0
    linarith
  ext j
  have hh := congrFun zero j
  change (x j-y j)/2=0 at hh
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound
