import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Sinkhorn–Knopp Positive Scaling:
    every 2×2 strictly positive matrix scales via positive diagonal vectors `r, c` to a doubly stochastic matrix (`C ≤ 1`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 < A i j) →
    ∃ r c : Fin 2 → ℝ, (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧
      (∀ i, C ≤ ∑ j : Fin 2, r i * A i j * c j ∧ (∑ j : Fin 2, r i * A i j * c j) = 1) ∧
      (∀ j, (∑ i : Fin 2, r i * A i j * c j) = 1)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro A hA
  let c : Fin 2 → ℝ := ![Real.sqrt (A 0 1*A 1 1),Real.sqrt (A 0 0*A 1 0)]
  let d (i : Fin 2) := A i 0*c 0 + A i 1*c 1
  let r (i : Fin 2) := (d i)⁻¹
  have hc : ∀ j, 0 < c j := by
    intro j
    fin_cases j
    · exact Real.sqrt_pos_of_pos (mul_pos (hA 0 1) (hA 1 1))
    · exact Real.sqrt_pos_of_pos (mul_pos (hA 0 0) (hA 1 0))
  have hd (i) : 0 < d i := add_pos (mul_pos (hA i 0) (hc 0)) (mul_pos (hA i 1) (hc 1))
  have hr (i) : 0 < r i := inv_pos.mpr (hd i)
  have hrow (i : Fin 2) : (∑ j : Fin 2, r i*A i j*c j)=1 := by
    rw [Fin.sum_univ_two]
    calc
      _ = (d i)⁻¹*d i := by dsimp [r,d]; ring
      _ = _ := inv_mul_cancel₀ (hd i).ne'
  have h0 : (c 0)^2 = A 0 1*A 1 1 := Real.sq_sqrt (mul_nonneg (hA 0 1).le (hA 1 1).le)
  have h1 : (c 1)^2 = A 0 0*A 1 0 := Real.sq_sqrt (mul_nonneg (hA 0 0).le (hA 1 0).le)
  have hex : (A 0 0*c 0)*(A 1 0*c 0) = (A 0 1*c 1)*(A 1 1*c 1) := by
    calc
      _ = (A 0 0*A 1 0)*(c 0)^2 := by ring
      _ = (A 0 1*A 1 1)*(c 1)^2 := by rw [h0,h1,mul_comm]
      _ = _ := by ring
  have hcol0 : (∑ i : Fin 2, r i*A i 0*c 0)=1 := by
    rw [Fin.sum_univ_two]
    dsimp only [r]
    field_simp [(hd 0).ne',(hd 1).ne']
    dsimp only [d]
    nlinarith only [hex]
  have hcol1 : (∑ i : Fin 2, r i*A i 1*c 1)=1 := by
    have h00 := hrow 0
    have h11 := hrow 1
    simp only [Fin.sum_univ_two] at h00 h11 hcol0 ⊢
    linarith only [h00,h11,hcol0]
  refine ⟨r,c,hr,hc,fun i => ⟨(hrow i).ge,hrow i⟩,?_⟩
  intro j
  fin_cases j
  · exact hcol0
  · exact hcol1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
