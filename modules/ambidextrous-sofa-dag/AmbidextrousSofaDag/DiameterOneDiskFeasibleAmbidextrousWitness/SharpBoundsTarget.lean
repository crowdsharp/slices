import AmbidextrousSofaDag.Specs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AmbidextrousSofaDag.DiameterOneDiskFeasibleAmbidextrousWitness

open Specs MeasureTheory
open scoped ENNReal

private noncomputable def center : ℂ := ⟨-3 / 2, 1 / 2⟩

private noncomputable def disk : Set (Fin 2 → ℝ) :=
  Complex.measurableEquivPi '' Metric.closedBall center (1 / 2)

private theorem disk_measurable : MeasurableSet disk :=
  Complex.measurableEquivPi.measurableSet_image.mpr Metric.isClosed_closedBall.measurableSet

private theorem disk_connected : IsConnected disk := by
  have hc : Continuous Complex.measurableEquivPi := by
    apply continuous_pi
    intro i
    fin_cases i
    · simpa using Complex.continuous_re
    · simpa using Complex.continuous_im
  exact (Metric.isConnected_closedBall (by norm_num : (0 : ℝ) ≤ 1 / 2)).image _ hc.continuousOn

private theorem disk_area : (volume disk).toReal = Real.pi / 4 := by
  have hm := Complex.volume_preserving_equiv_pi.measure_preimage disk_measurable.nullMeasurableSet
  rw [disk, Set.preimage_image_eq _ Complex.measurableEquivPi.injective] at hm
  change volume (Metric.closedBall center (1 / 2)) = volume disk at hm
  rw [← hm, Complex.volume_closedBall]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow] <;> ring

private theorem disk_squared {p : Fin 2 → ℝ} (hp : p ∈ disk) :
    (p 0 + 3 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hnorm : ‖z - center‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using hz
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hnorm
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp [center, Complex.sub_re, Complex.sub_im, pow_two] at hsq ⊢
  simpa only [neg_div, sub_neg_eq_add] using hsq

private theorem rotated_bounds (θ : ℝ) {p : Fin 2 → ℝ} (hp : p ∈ disk) :
    |Real.cos θ * (p 0 + 3 / 2) - Real.sin θ * (p 1 - 1 / 2)| ≤ 1 / 2 ∧
    |Real.sin θ * (p 0 + 3 / 2) + Real.cos θ * (p 1 - 1 / 2)| ≤ 1 / 2 := by
  let a := Real.cos θ * (p 0 + 3 / 2) - Real.sin θ * (p 1 - 1 / 2)
  let b := Real.sin θ * (p 0 + 3 / 2) + Real.cos θ * (p 1 - 1 / 2)
  have hnorm : a ^ 2 + b ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
        ((p 0 + 3 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2) := by dsimp [a, b]; ring
    _ ≤ (1 / 2 : ℝ) ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]; exact disk_squared hp
  have ha : a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [sq_nonneg b]
  have hb : b ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [sq_nonneg a]
  exact ⟨by simpa [a] using sq_le_sq.mp ha, by simpa [b] using sq_le_sq.mp hb⟩

private theorem corridor (a b x y : ℝ)
    (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2)
    (hx : x ≤ 1 / 2) (hy : y ≤ 1 / 2) (h : x = 1 / 2 ∨ y = 1 / 2) :
    (a+x ≤ 1 ∧ b+y ≤ 1) ∧ (0 ≤ b+y ∨ 0 ≤ a+x) ∧ ¬ (a+x < 0 ∧ b+y < 0) := by
  obtain ⟨ha0, ha1⟩ := abs_le.mp ha
  obtain ⟨hb0, hb1⟩ := abs_le.mp hb
  have hp : 0 ≤ b+y ∨ 0 ≤ a+x := by
    rcases h with hx' | hy'
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, hp, ?_⟩
  exact fun ⟨hn₁, hn₂⟩ => hp.elim (fun hh => (not_lt_of_ge hh) hn₂)
    (fun hh => (not_lt_of_ge hh) hn₁)

private noncomputable def θR (t : ℝ) := -(Real.pi / 2) * t
private noncomputable def θL (t : ℝ) := (Real.pi / 2) * t

private noncomputable def rightX (t : ℝ) := min (8*t - 7/2) (1/2)
private noncomputable def rightY (t : ℝ) := min (3/2 - 2*t) (1/2)
private noncomputable def leftX (t : ℝ) := -7/2 + 3*t

private noncomputable def txR (t : ℝ) :=
  rightX t + Real.cos (θR t) * (3/2) + Real.sin (θR t) * (1/2)
private noncomputable def tyR (t : ℝ) :=
  rightY t + Real.sin (θR t) * (3/2) - Real.cos (θR t) * (1/2)
private noncomputable def txL (t : ℝ) :=
  leftX t + Real.cos (θL t) * (3/2) + Real.sin (θL t) * (1/2)
private noncomputable def tyL (t : ℝ) :=
  -1/2 - Real.sin (θL t) * (3/2) + Real.cos (θL t) * (1/2)

theorem disk_feasible_ambidex_sofa_ok : DiameterOneDiskFeasibleAmbidextrousWitnessSpec := by
  refine ⟨disk, disk_measurable, disk_connected, ?_, ?_, ?_⟩
  · rw [disk_area]
    linarith [Real.pi_gt_three]
  · refine ⟨txR, tyR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold txR rightX θR; fun_prop
    · unfold tyR rightY θR; fun_prop
    · norm_num [txR, rightX, θR, min_def]
    · norm_num [tyR, rightY, θR, min_def]
    · norm_num [txR, rightX, θR, min_def, Real.cos_neg, Real.sin_neg]
    · norm_num [tyR, rightY, θR, min_def, Real.cos_neg, Real.sin_neg]
    · intro t _ p hp
      obtain ⟨ha, hb⟩ := rotated_bounds (θR t) hp
      have hc : rightX t = 1/2 ∨ rightY t = 1/2 := by
        by_cases ht : t ≤ 1/2
        · exact Or.inr (min_eq_right (by linarith))
        · exact Or.inl (min_eq_right (by linarith))
      have hs := corridor _ _ _ _ ha hb (min_le_right _ _) (min_le_right _ _) hc
      simp only [Set.mem_ofPred_eq, ite_true,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      convert hs using 3 <;> simp only [txR, tyR, θR, rightX, rightY] <;> ring
  · refine ⟨txL, tyL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold txL leftX θL; fun_prop
    · unfold tyL θL; fun_prop
    · norm_num [txL, leftX, θL]
    · norm_num [tyL, θL]
    · norm_num [txL, leftX, θL]
    · norm_num [tyL, θL]
    · intro t ht p hp
      obtain ⟨ha, hb⟩ := rotated_bounds (θL t) hp
      have hneg :
          |-(Real.sin (θL t) * (p 0 + 3/2) + Real.cos (θL t) * (p 1 - 1/2))| ≤ 1/2 := by
        simpa only [abs_neg] using hb
      have hs := corridor _ _ (leftX t) (1/2) ha hneg
        (by unfold leftX; linarith [ht.2]) le_rfl (Or.inr rfl)
      simp only [Set.mem_ofPred_eq, ite_true,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      convert hs using 3 <;> simp only [txL, tyL, θL, leftX] <;> ring

#print axioms disk_feasible_ambidex_sofa_ok

end AmbidextrousSofaDag.DiameterOneDiskFeasibleAmbidextrousWitness
