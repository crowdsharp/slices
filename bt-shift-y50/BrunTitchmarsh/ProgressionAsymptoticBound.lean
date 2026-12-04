import BrunTitchmarsh.ProgressionAsymptoticEnvelope

/-! Uniform eventual progression bounds for every shift below the manuscript parameter. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def progressionAsymptoticLevel (k : ℕ) (Y : ℝ) : ℝ :=
  Real.sqrt (Y/(2*progressionB k))

theorem progressionAsymptoticLevel_relation {k : ℕ} (hk : 0 < k) {Y : ℝ} (hY : 0 ≤ Y) :
    progressionAsymptoticLength k (progressionAsymptoticLevel k Y) = Y := by
  have hb := progressionB_pos hk
  unfold progressionAsymptoticLength progressionAsymptoticLevel
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem tendsto_progressionAsymptoticLevel {k : ℕ} (hk : 0 < k) :
    Tendsto (progressionAsymptoticLevel k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hb := progressionB_pos hk
  filter_upwards [eventually_ge_atTop (2*progressionB k*b^2)] with Y hY
  unfold progressionAsymptoticLevel
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (by positivity : 0 < 2*progressionB k)).mpr
  nlinarith

theorem tendsto_progression_shift_in_length {k : ℕ} (hk : 0 < k) :
    Tendsto (fun Y => progressionEffectiveShift k (progressionAsymptoticLevel k Y)) atTop
      (𝓝 (progressionAsymptoticShift k)) :=
  (tendsto_progressionEffectiveShift hk).comp (tendsto_progressionAsymptoticLevel hk)

theorem progression_quotient_unscale {k : ℕ} (hk : 0 < k) (Y D : ℝ) :
    (2*Y/D)/density k = 2*((k : ℝ)*Y)/((k.totient : ℝ)*D) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have ht : (k.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk).ne'
  rw [density_eq_totient]
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hk0,ht,hD]
    ring

theorem progressionPrimeCount_lt_of_effectiveShift {k : ℕ} (hk : 0 < k) {C W : ℝ}
    (hW : 7 ≤ W) (hD : 0 < Real.log (progressionAsymptoticLength k W)+C)
    (hC : C < progressionEffectiveShift k W) (a : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    progressionPrimeCount k a x ((k : ℝ)*progressionAsymptoticLength k W) <
      2*((k : ℝ)*progressionAsymptoticLength k W)/
        ((k.totient : ℝ)*(Real.log (progressionAsymptoticLength k W)+C)) := by
  have he := progressionAsymptoticEnvelope_pos hk (by linarith : 1 ≤ W)
  have hp := progressionPrimeCount_asymptoticEnvelope hk hW a hx
  unfold progressionEffectiveShift at hC
  have hg : Real.log (progressionAsymptoticLength k W)+C <
      2*progressionAsymptoticLength k W/progressionAsymptoticEnvelope k W := by linarith
  have hh := (lt_div_iff₀ he).mp hg
  have hscaled : density k * progressionPrimeCount k a x ((k : ℝ)*progressionAsymptoticLength k W) <
      2*progressionAsymptoticLength k W/(Real.log (progressionAsymptoticLength k W)+C) := by
    apply hp.trans_lt
    apply (lt_div_iff₀ hD).mpr
    nlinarith
  rw [← progression_quotient_unscale hk]
  apply (lt_div_iff₀ (density_pos hk)).mpr
  simpa only [mul_comm] using hscaled

theorem eventually_progressionPrimeCount_asymptotic_scaled {k : ℕ} (hk : 0 < k) {C : ℝ}
    (hC : C < progressionAsymptoticShift k) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℤ, ∀ x : ℝ, 0 ≤ x →
      progressionPrimeCount k a x ((k : ℝ)*Y) < 2*((k : ℝ)*Y)/((k.totient : ℝ)*(Real.log Y+C)) := by
  have hs := (tendsto_progression_shift_in_length hk).eventually (eventually_gt_nhds hC)
  have hw := (tendsto_progressionAsymptoticLevel hk).eventually (eventually_ge_atTop (7 : ℝ))
  have hd := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (-C))
  filter_upwards [hs,hw,hd,eventually_ge_atTop (0 : ℝ)] with Y hs hw hd hY
  intro a x hx
  have he := progressionAsymptoticLevel_relation hk hY
  have hD : 0 < Real.log (progressionAsymptoticLength k (progressionAsymptoticLevel k Y))+C := by
    rw [he]
    linarith
  simpa only [he] using progressionPrimeCount_lt_of_effectiveShift hk hw hD hs a hx

theorem eventually_progressionPrimeCount_asymptotic {k : ℕ} (hk : 0 < k) {C : ℝ}
    (hC : C < progressionAsymptoticShift k) :
    ∀ᶠ y : ℝ in atTop, ∀ a : ℤ, ∀ x : ℝ, 0 ≤ x →
      progressionPrimeCount k a x y < 2*y/((k.totient : ℝ)*(Real.log (y/k)+C)) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have ht : Tendsto (fun y : ℝ => y/(k : ℝ)) atTop atTop :=
    Tendsto.atTop_div_const (by positivity) tendsto_id
  have h := ht.eventually (eventually_progressionPrimeCount_asymptotic_scaled hk hC)
  simpa only [mul_div_cancel₀ _ hk0] using h

theorem exists_uniform_progression_threshold {k : ℕ} (hk : 0 < k) {C : ℝ}
    (hC : C < progressionAsymptoticShift k) :
    ∃ y0 : ℝ, (k : ℝ) ≤ y0 ∧ ∀ y : ℝ, y0 ≤ y → ∀ a : ℤ, ∀ x : ℝ, 0 ≤ x →
      progressionPrimeCount k a x y < 2*y/((k.totient : ℝ)*(Real.log (y/k)+C)) := by
  obtain ⟨y0,hy0⟩ := (eventually_progressionPrimeCount_asymptotic hk hC).exists_forall_of_atTop
  exact ⟨max y0 k,le_max_right _ _,fun y hy a x hx => hy0 y ((le_max_left _ _).trans hy) a x hx⟩

theorem exists_uniform_progression_epsilon {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ y0 : ℝ, (k : ℝ) ≤ y0 ∧ ∀ y : ℝ, y0 ≤ y → ∀ a : ℤ, ∀ x : ℝ, 0 ≤ x →
      progressionPrimeCount k a x y <
        2*y/((k.totient : ℝ)*(Real.log (y/k)+progressionAsymptoticShift k-ε)) := by
  simpa only [add_sub_assoc] using exists_uniform_progression_threshold hk
    (show progressionAsymptoticShift k-ε < progressionAsymptoticShift k by linarith)

theorem eventually_progressionPrimeCount_2426 {k : ℕ} (hk : 0 < k) :
    ∀ᶠ y : ℝ in atTop, ∀ a : ℤ, ∀ x : ℝ, 0 ≤ x →
      progressionPrimeCount k a x y < 2*y/((k.totient : ℝ)*(Real.log (y/k)+(1213 : ℝ)/500)) := by
  apply eventually_progressionPrimeCount_asymptotic hk
  have h := progressionAsymptoticShift_lower hk
  linarith

end BrunTitchmarsh
