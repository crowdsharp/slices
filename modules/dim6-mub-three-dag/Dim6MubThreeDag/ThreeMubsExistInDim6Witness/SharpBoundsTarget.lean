import Dim6MubThreeDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Dim6MubThreeDag.ThreeMubsExistInDim6Witness

open Specs
open scoped BigOperators

private noncomputable def raw2 (b : Fin 3) (i j : Fin 2) : ℂ :=
  if b = 0 then if i = j then 1 else 0
  else if b = 1 then (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ) i j
  else (!![1, Complex.I; 1, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) i j

private noncomputable def raw3 (b : Fin 3) (i j : Fin 3) : ℂ :=
  let z : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩
  let w : ℂ := ⟨-1/2, -(Real.sqrt 3 / 2)⟩
  if b = 0 then if i = j then 1 else 0
  else if b = 1 then (!![1, 1, 1; 1, z, w; 1, w, z] : Matrix (Fin 3) (Fin 3) ℂ) i j
  else (!![1, z, z; 1, w, 1; 1, 1, w] : Matrix (Fin 3) (Fin 3) ℂ) i j

private noncomputable def inner {n : ℕ} (v w : Fin n → ℂ) : ℂ :=
  ∑ k, (starRingEnd ℂ (v k)) * w k

private def RawOrthogonal {n : ℕ} (A : Fin 3 → Fin n → Fin n → ℂ) : Prop :=
  ∀ b i j, inner (A b i) (A b j) = if i = j then (if b = 0 then 1 else n) else 0

private def RawUnbiased {n : ℕ} (A : Fin 3 → Fin n → Fin n → ℂ) : Prop :=
  ∀ b c i j, b ≠ c → Complex.normSq (inner (A b i) (A c j)) = if b = 0 ∨ c = 0 then 1 else n

private theorem raw2_orthogonal : RawOrthogonal raw2 := by
  intro b i j
  fin_cases b <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [raw2, inner, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]

private theorem raw2_unbiased : RawUnbiased raw2 := by
  intro b c i j h
  fin_cases b <;> fin_cases c <;> norm_num at h <;> fin_cases i <;> fin_cases j <;>
    norm_num [raw2, inner, Fin.sum_univ_two, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]

set_option maxHeartbeats 500000 in
private theorem raw3_orthogonal : RawOrthogonal raw3 := by
  intro b i j
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases b <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [raw3, inner, Fin.sum_univ_three,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im] <;>
    nlinarith only [hs]

set_option maxHeartbeats 600000 in
private theorem raw3_unbiased : RawUnbiased raw3 := by
  intro b c i j h
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases b <;> fin_cases c <;> norm_num at h <;> fin_cases i <;> fin_cases j <;>
    norm_num [raw3, inner, Fin.sum_univ_three, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im] <;>
    (ring_nf; simp [hs]) <;> nlinarith only [hs]

private noncomputable def scale (n : ℕ) (b : Fin 3) : ℝ :=
  if b = 0 then 1 else Real.sqrt (1 / n)

private theorem scale_sq (n : ℕ) (b : Fin 3) : scale n b ^ 2 = if b = 0 then 1 else (1 / n : ℝ) := by
  unfold scale
  split_ifs <;> simp [Real.sq_sqrt]

private noncomputable def unitRows {n : ℕ} (A : Fin 3 → Fin n → Fin n → ℂ)
    (b : Fin 3) (i j : Fin n) : ℂ := (scale n b : ℂ) * A b i j

private theorem inner_unitRows {n : ℕ} (A : Fin 3 → Fin n → Fin n → ℂ)
    (b c : Fin 3) (i j : Fin n) :
    inner (unitRows A b i) (unitRows A c j) =
      (↑(scale n b * scale n c) : ℂ) * inner (A b i) (A c j) := by
  unfold inner unitRows
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

private theorem orthogonal_rows {n : ℕ} (hn : 0 < n) {A : Fin 3 → Fin n → Fin n → ℂ}
    (hA : RawOrthogonal A) (b : Fin 3) (i j : Fin n) :
    inner (unitRows A b i) (unitRows A b j) = if i = j then 1 else 0 := by
  rw [inner_unitRows, hA, ← pow_two, scale_sq]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  split_ifs <;> push_cast <;> simp [hnC]

private theorem unbiased_rows {n : ℕ} (hn : 0 < n) {A : Fin 3 → Fin n → Fin n → ℂ}
    (hA : RawUnbiased A) (b c : Fin 3) (i j : Fin n) (hbc : b ≠ c) :
    ‖inner (unitRows A b i) (unitRows A c j)‖^2 = 1 / (n : ℝ) := by
  rw [inner_unitRows, Complex.sq_norm, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two, mul_pow,
    scale_sq, scale_sq, hA b c i j hbc]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp_all

private noncomputable def tensor (b : Fin 3) (i j : Fin 6) : ℂ :=
  let x : Fin 2 × Fin 3 := finProdFinEquiv.symm i
  let y : Fin 2 × Fin 3 := finProdFinEquiv.symm j
  unitRows raw2 b x.1 y.1 * unitRows raw3 b x.2 y.2

private theorem inner_tensor (b c : Fin 3) (i j : Fin 6) :
    inner (tensor b i) (tensor c j) =
      inner (unitRows raw2 b (finProdFinEquiv.symm i : Fin 2 × Fin 3).1)
        (unitRows raw2 c (finProdFinEquiv.symm j : Fin 2 × Fin 3).1) *
      inner (unitRows raw3 b (finProdFinEquiv.symm i : Fin 2 × Fin 3).2)
        (unitRows raw3 c (finProdFinEquiv.symm j : Fin 2 × Fin 3).2) := by
  unfold inner
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6) (fun k =>
    starRingEnd ℂ (tensor b i k) * tensor c j k), Fintype.sum_prod_type]
  simp only [tensor, Equiv.symm_apply_apply, map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem three_mubs_dim6_ok : ThreeMubsExistInDim6WitnessSpec := by
  refine ⟨tensor, ?_, ?_⟩
  · intro b i j
    change inner (tensor b i) (tensor b j) = _
    rw [inner_tensor, orthogonal_rows (by decide) raw2_orthogonal,
      orthogonal_rows (by decide) raw3_orthogonal]
    by_cases h : i = j
    · subst j
      simp
    · have he : (finProdFinEquiv.symm i : Fin 2 × Fin 3) ≠ finProdFinEquiv.symm j :=
        fun h' => h (finProdFinEquiv.symm.injective h')
      by_cases h₁ : (finProdFinEquiv.symm i : Fin 2 × Fin 3).1 =
          (finProdFinEquiv.symm j : Fin 2 × Fin 3).1
      · have h₂ : (finProdFinEquiv.symm i : Fin 2 × Fin 3).2 ≠
            (finProdFinEquiv.symm j : Fin 2 × Fin 3).2 := fun h' => he (Prod.ext h₁ h')
        simp [h, h₂]
      · simp [h, h₁]
  · intro b c i j h
    change ‖inner (tensor b i) (tensor c j)‖^2 = _
    rw [inner_tensor, norm_mul, mul_pow, unbiased_rows (by decide) raw2_unbiased _ _ _ _ h,
      unbiased_rows (by decide) raw3_unbiased _ _ _ _ h]
    norm_num

#print axioms three_mubs_dim6_ok

end Dim6MubThreeDag.ThreeMubsExistInDim6Witness
