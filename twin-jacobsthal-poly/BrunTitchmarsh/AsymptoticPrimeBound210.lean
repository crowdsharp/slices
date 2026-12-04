import BrunTitchmarsh.AsymptoticEnvelope210

/-! Uniform eventual prime bounds at every shift below the exact asymptotic
parameter. The threshold is existential; explicit finite coverage is separate. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def asymptoticLevel210 (y : ℝ) : ℝ := Real.sqrt (y / (2 * selbergB210))

theorem asymptoticLevel210_relation {y : ℝ} (hy : 0 ≤ y) :
    asymptoticLength210 (asymptoticLevel210 y) = y := by
  have hb := selbergB210_bounds.1
  unfold asymptoticLength210 asymptoticLevel210
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem tendsto_asymptoticLevel210 : Tendsto asymptoticLevel210 atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hb := selbergB210_bounds.1
  filter_upwards [eventually_ge_atTop (2 * selbergB210 * b^2)] with y hy
  unfold asymptoticLevel210
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (by positivity : 0 < 2 * selbergB210)).mpr
  nlinarith

theorem tendsto_asymptotic_shift_in_length210 :
    Tendsto (fun y => asymptoticEffectiveShift210 (asymptoticLevel210 y)) atTop
      (𝓝 selbergAsymptoticShift210) :=
  tendsto_asymptoticEffectiveShift210.comp tendsto_asymptoticLevel210

theorem primeCounting_lt_of_asymptotic_shift210 {C W x : ℝ}
    (hW : 7 ≤ W) (hD : 0 < Real.log (asymptoticLength210 W) + C)
    (hC : C < asymptoticEffectiveShift210 W) :
    intervalPrimeCount x (asymptoticLength210 W) <
      2 * asymptoticLength210 W / (Real.log (asymptoticLength210 W) + C) := by
  have he := asymptoticEnvelope210_pos (by linarith : 1 ≤ W)
  have hp := primeCounting_asymptoticEnvelope210 (x := x) hW
  unfold asymptoticEffectiveShift210 at hC
  have hg : Real.log (asymptoticLength210 W) + C <
      2 * asymptoticLength210 W / asymptoticEnvelope210 W := by linarith
  have hh := (lt_div_iff₀ he).mp hg
  apply hp.trans_lt
  apply (lt_div_iff₀ hD).mpr
  nlinarith

/-- One threshold works simultaneously for all starting points, not separately
for each fixed origin. No prime-counting asymptotic is used to control x. -/
theorem eventually_primeCounting_asymptotic210 {C : ℝ}
    (hC : C < selbergAsymptoticShift210) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ,
      intervalPrimeCount x y < 2 * y / (Real.log y + C) := by
  have hs : ∀ᶠ y : ℝ in atTop, C < asymptoticEffectiveShift210 (asymptoticLevel210 y) :=
    tendsto_asymptotic_shift_in_length210.eventually (eventually_gt_nhds hC)
  have hw : ∀ᶠ y : ℝ in atTop, 7 ≤ asymptoticLevel210 y :=
    tendsto_asymptoticLevel210.eventually (eventually_ge_atTop 7)
  have hd : ∀ᶠ y : ℝ in atTop, -C < Real.log y :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (-C))
  filter_upwards [hs, hw, hd, eventually_ge_atTop (0 : ℝ)] with y hs hw hd hy
  intro x
  have he := asymptoticLevel210_relation hy
  have hD : 0 < Real.log (asymptoticLength210 (asymptoticLevel210 y)) + C := by
    rw [he]
    linarith
  simpa only [he] using primeCounting_lt_of_asymptotic_shift210 (x := x) hw hD hs

theorem exists_uniform_primeCounting_threshold210 {C : ℝ}
    (hC : C < selbergAsymptoticShift210) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ x : ℝ,
      intervalPrimeCount x y < 2 * y / (Real.log y + C) := by
  obtain ⟨Y, hY⟩ := (eventually_primeCounting_asymptotic210 hC).exists_forall_of_atTop
  refine ⟨max Y 1, le_max_right _ _, fun y hy x => hY y ((le_max_left _ _).trans hy) x⟩

theorem exists_uniform_primeCounting_epsilon210 {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ x : ℝ,
      intervalPrimeCount x y < 2 * y / (Real.log y + (selbergAsymptoticShift210 - ε)) :=
  exists_uniform_primeCounting_threshold210 (by linarith)

theorem eventually_primeCounting_2426 :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ,
      intervalPrimeCount x y < 2 * y / (Real.log y + 1213 / 500) := by
  apply eventually_primeCounting_asymptotic210
  have h := selbergAsymptoticShift210_lower
  linarith

theorem exists_uniform_primeCounting_threshold_2426 :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ x : ℝ,
      intervalPrimeCount x y < 2 * y / (Real.log y + 1213 / 500) := by
  apply exists_uniform_primeCounting_threshold210
  have h := selbergAsymptoticShift210_lower
  linarith

theorem eventually_primeCounting_sub_asymptotic210 {C : ℝ}
    (hC : C < selbergAsymptoticShift210) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ,
      (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
        2 * y / (Real.log y + C) := by
  filter_upwards [eventually_primeCounting_asymptotic210 hC, eventually_ge_atTop (0 : ℝ)]
    with y hy hy0
  intro x
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using hy x

theorem eventually_primeInterval_card_asymptotic210 {C : ℝ}
    (hC : C < selbergAsymptoticShift210) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
      ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + C) := by
  filter_upwards [eventually_primeCounting_asymptotic210 hC, eventually_ge_atTop (0 : ℝ)]
    with y hy hy0
  intro x hx
  rw [primeInterval_card_eq_primeCounting_sub hx hy0]
  exact hy x

end BrunTitchmarsh
