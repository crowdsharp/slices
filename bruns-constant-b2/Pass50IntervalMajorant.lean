import Pass50SharpSignBound

namespace TwinBrunSieve.Certificate50
open Set MeasureTheory
open Certificate48 Certificate49

theorem signPrimitive_add_sincSquare_ge_sign (x : ℝ) :
    Real.sign x ≤ signPrimitive x+sincSquare x := by
  have h := (abs_le.mp (sharp_sign_approximation x)).2
  linarith

theorem signPrimitive_le_sign_add_sincSquare (x : ℝ) :
    signPrimitive x ≤ Real.sign x+sincSquare x := by
  have h := (abs_le.mp (sharp_sign_approximation x)).1
  linarith

/-- The explicit real interval majorant, including both endpoints of a degenerate interval. -/
noncomputable def intervalMajorant (a b x : ℝ) : ℝ :=
  (signPrimitive (x-a)+signPrimitive (b-x)+sincSquare (x-a)+sincSquare (b-x))/2

theorem intervalMajorant_continuous (a b : ℝ) : Continuous (intervalMajorant a b) := by
  have h1 := signPrimitive_continuous.comp (continuous_id.sub continuous_const : Continuous (fun x : ℝ => x-a))
  have h2 := signPrimitive_continuous.comp (continuous_const.sub continuous_id : Continuous (fun x : ℝ => b-x))
  have k1 := sincSquare_continuous.comp (continuous_id.sub continuous_const : Continuous (fun x : ℝ => x-a))
  have k2 := sincSquare_continuous.comp (continuous_const.sub continuous_id : Continuous (fun x : ℝ => b-x))
  exact (((h1.add h2).add k1).add k2).div_const 2

/-- Pointwise domination is proved on the closed interval, including length zero. -/
theorem intervalMajorant_majorizes {a b x : ℝ} (hx : x ∈ Icc a b) :
    1 ≤ intervalMajorant a b x := by
  have h1 := signPrimitive_add_sincSquare_ge_one (sub_nonneg.mpr hx.1)
  have h2 := signPrimitive_add_sincSquare_ge_one (sub_nonneg.mpr hx.2)
  dsimp only [intervalMajorant]
  linarith

theorem intervalMajorant_outside_bounds {a b x : ℝ} (hab : a ≤ b) (hx : x ∉ Icc a b) :
    0 ≤ intervalMajorant a b x ∧
      intervalMajorant a b x ≤ sincSquare (x-a)+sincSquare (b-x) := by
  have h1 := signPrimitive_add_sincSquare_ge_sign (x-a)
  have h2 := signPrimitive_add_sincSquare_ge_sign (b-x)
  have h3 := signPrimitive_le_sign_add_sincSquare (x-a)
  have h4 := signPrimitive_le_sign_add_sincSquare (b-x)
  by_cases hxa : a ≤ x
  · have hbx : b < x := lt_of_not_ge (fun h => hx ⟨hxa,h⟩)
    rw [Real.sign_of_pos (by linarith : 0 < x-a)] at h1 h3
    rw [Real.sign_of_neg (by linarith : b-x < 0)] at h2 h4
    dsimp only [intervalMajorant]
    constructor <;> linarith
  · have hxa' : x < a := lt_of_not_ge hxa
    rw [Real.sign_of_neg (by linarith : x-a < 0)] at h1 h3
    rw [Real.sign_of_pos (by linarith : 0 < b-x)] at h2 h4
    dsimp only [intervalMajorant]
    constructor <;> linarith

theorem intervalMajorant_nonneg {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    0 ≤ intervalMajorant a b x := by
  by_cases hx : x ∈ Icc a b
  · exact zero_le_one.trans (intervalMajorant_majorizes hx)
  · exact (intervalMajorant_outside_bounds hab hx).1

theorem intervalMajorant_inside_upper {a b x : ℝ} (hx : x ∈ Icc a b) :
    intervalMajorant a b x ≤ 1+sincSquare (x-a)+sincSquare (b-x) := by
  have h1 := (signPrimitive_mem_Icc_nonneg (sub_nonneg.mpr hx.1)).2
  have h2 := (signPrimitive_mem_Icc_nonneg (sub_nonneg.mpr hx.2)).2
  dsimp only [intervalMajorant]
  linarith [sincSquare_nonneg (x-a),sincSquare_nonneg (b-x)]

theorem intervalMajorant_envelope {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalMajorant a b x ≤
      (Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) x+sincSquare (x-a)+sincSquare (b-x) := by
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx]
    exact intervalMajorant_inside_upper hx
  · rw [indicator_of_not_mem hx]
    simpa only [zero_add] using (intervalMajorant_outside_bounds hab hx).2

theorem intervalMajorant_integrable {a b : ℝ} (hab : a ≤ b) :
    Integrable (intervalMajorant a b) := by
  have h0 : Integrable ((Icc a b).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (continuous_const.integrableOn_Icc (μ := volume)).integrable_indicator measurableSet_Icc
  have h1 := sincSquare_integrable.comp_sub_right a
  have h2 := sincSquare_integrable.comp_sub_left b
  apply ((h0.add h1).add h2).mono' (intervalMajorant_continuous a b).aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs,abs_of_nonneg (intervalMajorant_nonneg hab x)] using
    intervalMajorant_envelope hab x

end TwinBrunSieve.Certificate50
