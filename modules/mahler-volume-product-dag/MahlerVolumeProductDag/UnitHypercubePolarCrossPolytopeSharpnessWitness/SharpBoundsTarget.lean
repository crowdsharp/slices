import MahlerVolumeProductDag.Specs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace MahlerVolumeProductDag.UnitHypercubePolarCrossPolytopeSharpnessWitness

open MeasureTheory
theorem cube_crosspoly_4d_fact_ok : MahlerVolumeProductDag.Specs.UnitHypercubePolarCrossPolytopeSharpnessWitnessSpec := by
  classical
  intro d hd
  dsimp only
  let Cube : Set (Fin d → ℝ) := {x | ∀ i : Fin d, -1 ≤ x i ∧ x i ≤ 1}
  let polar : Set (Fin d → ℝ) := {y | ∀ x ∈ Cube, (∑ i : Fin d, x i * y i) ≤ 1}
  change (4 : ℝ)^d / (d.factorial : ℝ) ≤ (volume Cube).toReal * (volume polar).toReal
  have hCube : Cube = Set.Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ : Fin d => (1 : ℝ)) := by
    ext x
    simp only [Cube, Set.mem_Icc, Pi.le_def, Set.mem_ofPred_eq]
    exact forall_and
  have hvol : (volume Cube).toReal = (2 : ℝ)^d := by
    rw [hCube, Real.volume_Icc_pi_toReal (by intro i; norm_num)]
    norm_num
  have hpolar : polar = {y : Fin d → ℝ | (∑ i, |y i|) ≤ 1} := by
    ext y
    constructor
    · intro hy
      let x (i : Fin d) : ℝ := if y i < 0 then -1 else 1
      have hx : x ∈ Cube := by
        intro i
        dsimp [x]
        split_ifs <;> norm_num
      have hh := hy x hx
      change (∑ i, |y i|) ≤ 1
      refine (Finset.sum_congr rfl ?_).trans_le hh
      intro i _
      dsimp [x]
      split_ifs with h
      · rw [abs_of_neg h, neg_one_mul]
      · rw [abs_of_nonneg (le_of_not_gt h), one_mul]
    · intro hy x hx
      refine (Finset.sum_le_sum fun i _ => ?_).trans hy
      have hab : |x i| ≤ 1 := abs_le.mpr (hx i)
      calc
        x i * y i ≤ |x i * y i| := le_abs_self _
        _ = |x i| * |y i| := abs_mul _ _
        _ ≤ |y i| := by simpa using mul_le_mul_of_nonneg_right hab (abs_nonneg (y i))
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hp := MeasureTheory.volume_sum_rpow_le (ι := Fin d) (p := 1) (by norm_num) 1
  have hp' : volume polar = ENNReal.ofReal ((2 : ℝ)^d / (d.factorial : ℝ)) := by
    rw [hpolar]
    have hγ : Real.Gamma ((1 : ℝ) + 1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
    simpa [Real.Gamma_nat_eq_factorial, hγ] using hp
  rw [hvol, hp', ENNReal.toReal_ofReal (by positivity)]
  have hmul : ((4 : ℝ)^d) = (2 : ℝ)^d * (2 : ℝ)^d := by rw [← mul_pow]; norm_num
  rw [hmul, mul_div_assoc]

end MahlerVolumeProductDag.UnitHypercubePolarCrossPolytopeSharpnessWitness
