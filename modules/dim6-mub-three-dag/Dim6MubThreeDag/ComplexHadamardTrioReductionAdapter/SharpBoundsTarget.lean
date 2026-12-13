import Dim6MubThreeDag.Specs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

open scoped Classical

namespace Dim6MubThreeDag.ComplexHadamardTrioReductionAdapter


theorem complex_hadamard_trio_mub6_ok : Dim6MubThreeDag.Specs.ComplexHadamardTrioReductionAdapterSpec := by
  classical
  intro ⟨U, hU, hM⟩
  let M (b : Fin 4) : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of (U b)
  have hMat (b c : Fin 4) (i j : Fin 6) :
      (M c * (M b).conjTranspose) j i =
        ∑ k : Fin 6, (starRingEnd ℂ (U b i k)) * U c j k := by
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, starRingEnd_apply]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hOne (b : Fin 4) : M b * (M b).conjTranspose = 1 := by
    ext i j
    rw [hMat b b j i, hU b j i, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hInv : (M 0).conjTranspose * M 0 = 1 := mul_eq_one_comm.mp (hOne 0)
  let H (b : Fin 3) := M b.succ * (M 0).conjTranspose
  have hGram (b c : Fin 3) : H c * (H b).conjTranspose =
      M c.succ * (M b.succ).conjTranspose := by
    simp only [H, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    conv_lhs => rw [mul_assoc, ← mul_assoc ((M 0).conjTranspose), hInv, one_mul]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro b i k
    change ‖(M b.succ * (M 0).conjTranspose) i k‖ ^ 2 = _
    rw [hMat]
    exact hM 0 b.succ k i (Ne.symm (Fin.succ_ne_zero b))
  · intro b i j
    have hh := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℂ => A j i) ((hGram b b).trans (hOne b.succ))
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm, eq_comm] using hh
  · intro b c i j hbc
    have hh := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℂ => A j i) (hGram b c)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
      (show ‖(H c * (H b).conjTranspose) j i‖ ^ 2 = (1 / 6 : ℝ) by
        rw [hh, hMat]
        exact hM b.succ c.succ i j (fun h => hbc (Fin.succ_injective _ h)))

end Dim6MubThreeDag.ComplexHadamardTrioReductionAdapter
