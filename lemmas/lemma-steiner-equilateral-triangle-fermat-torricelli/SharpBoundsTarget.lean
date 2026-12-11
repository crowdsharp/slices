/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_steiner_equilateral_triangle_fermat_torricelli/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Fermat–Torricelli n = 3 Equilateral Triangle Exact Ratio (L_Steiner / L_MST = √3 / (1 + 1) = √3 / 2) (`lemma-steiner-equilateral-triangle-fermat-torricelli`): For the unit equilateral triangle {(0,0), (1,0), (1/2, √3/2)}, any 2-edge spanning tree has length 2 while the Fermat–Torricelli centroid (1/2, √3/6) connects to all 3 corners with total length 3 · (1/√3) = √3, certifying the exact ratio √3/2 ≈ 0.8660254! -/
def lemma_steiner_equilateral_triangle_fermat_torricelli_spec : Prop :=
  let p₀ : Fin 2 → ℝ := ![0, 0]
  let p₁ : Fin 2 → ℝ := ![1, 0]
  let p₂ : Fin 2 → ℝ := ![1 / 2, Real.sqrt 3 / 2]
  let c  : Fin 2 → ℝ := ![1 / 2, Real.sqrt 3 / 6]
  let d := fun a b : Fin 2 → ℝ => Real.sqrt (((a 0 - b 0) ^ 2) + ((a 1 - b 1) ^ 2))
  (d p₀ c + d p₁ c + d p₂ c = Real.sqrt 3) ∧
  (d p₀ p₁ + d p₁ p₂ = 2)

theorem target_lemma : lemma_steiner_equilateral_triangle_fermat_torricelli_spec := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs := Real.sqrt_nonneg (3:ℝ)
  have hA : Real.sqrt ((0-(1/2:ℝ))^2 + (0-Real.sqrt 3/6)^2) = Real.sqrt 3/3 := by
    rw [show (0-(1/2:ℝ))^2 + (0-Real.sqrt 3/6)^2 = (Real.sqrt 3/3)^2 by nlinarith]
    exact Real.sqrt_sq (by linarith)
  have hB : Real.sqrt ((1-(1/2:ℝ))^2 + (0-Real.sqrt 3/6)^2) = Real.sqrt 3/3 := by
    rw [show (1-(1/2:ℝ))^2 + (0-Real.sqrt 3/6)^2 = (Real.sqrt 3/3)^2 by nlinarith]
    exact Real.sqrt_sq (by linarith)
  have hC : Real.sqrt (((1/2:ℝ)-(1/2:ℝ))^2 + (Real.sqrt 3/2-Real.sqrt 3/6)^2) =
      Real.sqrt 3/3 := by
    rw [show ((1/2:ℝ)-(1/2:ℝ))^2 + (Real.sqrt 3/2-Real.sqrt 3/6)^2 =
      (Real.sqrt 3/3)^2 by nlinarith]
    exact Real.sqrt_sq (by linarith)
  have hD : Real.sqrt ((1-(1/2:ℝ))^2 + (0-Real.sqrt 3/2)^2) = 1 := by
    rw [show (1-(1/2:ℝ))^2 + (0-Real.sqrt 3/2)^2 = 1 by nlinarith, Real.sqrt_one]
  unfold lemma_steiner_equilateral_triangle_fermat_torricelli_spec
  change
    Real.sqrt ((0-(1/2:ℝ))^2 + (0-Real.sqrt 3/6)^2) +
    Real.sqrt ((1-(1/2:ℝ))^2 + (0-Real.sqrt 3/6)^2) +
    Real.sqrt (((1/2:ℝ)-(1/2:ℝ))^2 + (Real.sqrt 3/2-Real.sqrt 3/6)^2) = _ ∧
    Real.sqrt ((0-(1:ℝ))^2 + (0-0:ℝ)^2) +
    Real.sqrt ((1-(1/2:ℝ))^2 + (0-Real.sqrt 3/2)^2) = _
  rw [hA,hB,hC,hD]
  constructor
  · linarith
  · norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
