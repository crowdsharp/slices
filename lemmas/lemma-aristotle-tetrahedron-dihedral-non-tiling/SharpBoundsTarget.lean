import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Aristotle's Error Refuted: Regular Tetrahedron Dihedral Angle arccos(1/3) Does Not Divide 2π (5 arccos(1/3) < 2π < 6 arccos(1/3)) (`lemma-aristotle-tetrahedron-dihedral-non-tiling`): Evaluates exact Chebyshev polynomials at cos θ = 1/3 (the regular tetrahedron dihedral cosine): 5 θ leaves a positive angular gap 2π − 5 arccos(1/3) > 0 while 6 θ > 2π (since θ > π/3 = arccos(1/2)), proving congruent regular tetrahedra CANNOT tile ℝ³ edge-to-edge! -/
def lemma_aristotle_tetrahedron_dihedral_non_tiling_spec : Prop :=
  let θ := Real.arccos (1 / 3 : ℝ)
  (Real.pi / 3 < θ) ∧ (5 * θ < 2 * Real.pi) ∧ (2 * Real.pi < 6 * θ)

theorem target_lemma : lemma_aristotle_tetrahedron_dihedral_non_tiling_spec := by
  dsimp only [lemma_aristotle_tetrahedron_dihedral_non_tiling_spec]
  have hp := Real.pi_pos
  have low : Real.pi/3 < Real.arccos (1/3:ℝ) := by
    calc
      _ = Real.arccos (Real.cos (Real.pi/3)) := (Real.arccos_cos (by linarith) (by linarith)).symm
      _ < _ := Real.arccos_lt_arccos (by norm_num) (by rw [Real.cos_pi_div_three]; norm_num) (Real.cos_le_one _)
  have hcos : Real.cos (2*(Real.pi/5)) < (1/3:ℝ) := by
    rw [Real.cos_two_mul,Real.cos_pi_div_five]
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    have hu : Real.sqrt 5 < 7/3 := by nlinarith [Real.sqrt_nonneg 5]
    nlinarith
  have hu : Real.arccos (1/3:ℝ) < 2*(Real.pi/5) := by
    rw [←Real.arccos_cos (x := 2*(Real.pi/5)) (by linarith) (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos (by norm_num)
  exact ⟨low,by linarith,by linarith⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
