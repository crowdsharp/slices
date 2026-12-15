import QuantumKleinPinskerDag.Specs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped Matrix

namespace QuantumKleinPinskerDag.OrthonormalOverlapDoublyStochasticWitness

theorem orthonormal_overlap_ds_ok : Specs.OrthonormalOverlapDoublyStochasticWitnessSpec := by
  classical
  intro n U V hU hV
  let A : Matrix (Fin n) (Fin n) ℝ := U
  let B : Matrix (Fin n) (Fin n) ℝ := V
  have hA : A * Aᵀ = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hU i j
  have hB : B * Bᵀ = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hV i j
  have hBt : Bᵀ * B = 1 := mul_eq_one_comm.mp hB
  let W := A * Bᵀ
  have hW : W * Wᵀ = 1 := by
    change (A * Bᵀ) * (A * Bᵀ)ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      _ = A * ((Bᵀ * B) * Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBt, one_mul, hA]
  have hWt : Wᵀ * W = 1 := mul_eq_one_comm.mp hW
  constructor
  · intro i
    change (∑ j, W i j ^ 2) = 1
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true, pow_two] using
      congrFun (congrFun hW i) i
  · intro j
    change (∑ i, W i j ^ 2) = 1
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true, pow_two] using
      congrFun (congrFun hWt j) j

#print axioms orthonormal_overlap_ds_ok
end QuantumKleinPinskerDag.OrthonormalOverlapDoublyStochasticWitness
