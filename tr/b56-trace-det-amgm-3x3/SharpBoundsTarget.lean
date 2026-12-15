import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for `3×3` PSD Trace–Determinant AM-GM:
    `det A ≤ C · (tr A / 3)^3` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
    (∀ i j, A i j = A j i) →
    (∀ x : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i * A i j * x j) →
    A.det ≤ C * ((∑ i : Fin 3, A i i) / (3 : ℝ)) ^ 3

end SharpBounds

namespace SharpBounds

private theorem fischer (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, A i j = A j i)
    (h : ∀ x : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i*A i j*x j) :
    A.det ≤ A 0 0 * (A 1 1*A 2 2-(A 1 2)^2) := by
  have hp := h ![0,A 0 2,-A 0 1]
  simp [Fin.sum_univ_succ,hs 2 1] at hp
  rw [Matrix.det_fin_three,hs 1 0,hs 2 0,hs 2 1]
  nlinarith only [hp]

private theorem diag_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ x : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i*A i j*x j) (i : Fin 3) :
    0 ≤ A i i := by
  have h' := h (fun j => if j=i then 1 else 0)
  simpa [ite_mul,mul_ite,Finset.sum_ite_irrel] using h'

private theorem powCube (t : ℝ) (ht : 0≤t) : (t^(1/3:ℝ))^3 = t := by
  rw [← Real.rpow_natCast,← Real.rpow_mul ht]
  norm_num

private theorem threeAMGM (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    a*b*c ≤ ((a+b+c)/3)^3 := by
  have hw : (0:ℝ) ≤ 1/3 := by norm_num
  have h := Real.geom_mean_le_arith_mean3_weighted hw hw hw ha hb hc (by norm_num)
  have hnon : 0 ≤ a^(1/3:ℝ)*b^(1/3:ℝ)*c^(1/3:ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) (Real.rpow_nonneg hc _)
  have h3 := pow_le_pow_left₀ hnon h 3
  rw [mul_pow,mul_pow,powCube _ ha,powCube _ hb,powCube _ hc] at h3
  convert h3 using 1 <;> ring

theorem target_bound : target_pred (1:ℝ) := by
  intro A hs h
  have ha := diag_nonneg A h 0
  have hb := diag_nonneg A h 1
  have hc := diag_nonneg A h 2
  rw [one_mul]
  calc
    A.det ≤ A 0 0*(A 1 1*A 2 2-(A 1 2)^2) := fischer A hs h
    _ ≤ A 0 0*(A 1 1*A 2 2) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) ha
    _ ≤ _ := by
      simp [Fin.sum_univ_succ]
      simpa only [mul_assoc,add_assoc] using threeAMGM _ _ _ ha hb hc

end SharpBounds

#print axioms SharpBounds.target_bound
