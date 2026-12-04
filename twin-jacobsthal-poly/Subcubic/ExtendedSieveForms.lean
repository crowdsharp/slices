import Subcubic.ExtendedSieveQuadrature
import Oppermann.LowerSieveApplication

/-! Explicit interface for the published linear-sieve formulas cited before
Lemma 4.4 (Bordignon--Johnston--Starichkova, Theorem 6). Only the formulas
are external inputs; monotonicity and every quadrature inequality are
proved in this project. No window positivity is assumed here. -/
namespace Subcubic
open Set

structure PublishedExtendedSieveForms (γ : ℝ) (F f : ℝ → ℝ) : Prop where
  upper_initial : Oppermann.UpperClosedFormInput γ F
  upper_extended : ∀ u : ℝ, 3 ≤ u → u ≤ 5 → F u = 2*Real.exp γ*extendedSieveF u
  lower_initial : Oppermann.LowerClosedFormInput γ f
  lower_extended : ∀ s : ℝ, 4 ≤ s → s ≤ 6 → f s = 2*Real.exp γ*extendedSievef s

noncomputable def normalizedSieveNumerator (u : ℝ) : ℝ :=
  if u ≤ 3 then 1 else sieveNumerator u

theorem normalizedSieveNumerator_one_le {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ normalizedSieveNumerator u := by
  unfold normalizedSieveNumerator
  split_ifs with h
  · exact le_rfl
  · exact sieveNumerator_one_le (le_of_not_ge h)

theorem normalizedSieveNumerator_monotone :
    MonotoneOn normalizedSieveNumerator (Icc 1 5) := by
  intro u hu v hv huv
  by_cases hv3 : v ≤ 3
  · simp [normalizedSieveNumerator, hv3, huv.trans hv3]
  by_cases hu3 : u ≤ 3
  · simp only [normalizedSieveNumerator, if_pos hu3, if_neg hv3]
    exact sieveNumerator_one_le (le_of_not_ge hv3)
  · simp only [normalizedSieveNumerator, if_neg hu3, if_neg hv3]
    exact sieveNumerator_strictMono.monotoneOn
      ⟨le_of_not_ge hu3, hu.2⟩ ⟨le_of_not_ge hv3, hv.2⟩ huv

theorem upper_formula_join (γ : ℝ) :
    2*Real.exp γ*extendedSieveF 3 = 2*Real.exp γ/3 := by
  rw [extendedSieveF_three]; ring

theorem lower_formula_join (γ : ℝ) :
    2*Real.exp γ*extendedSievef 4 = 2*Real.exp γ*Real.log 3/4 := by
  rw [extendedSievef_four]; ring

theorem published_upper_normalization {γ : ℝ} {F f : ℝ → ℝ}
    (h : PublishedExtendedSieveForms γ F f) {u : ℝ} (hu : u ∈ Icc 1 5) :
    u*F u/(2*Real.exp γ) = normalizedSieveNumerator u := by
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have he0 := (Real.exp_pos γ).ne'
  unfold normalizedSieveNumerator
  split_ifs with hh
  · rw [h.upper_initial u (by linarith [hu.1]) hh]
    field_simp
  · rw [h.upper_extended u (le_of_not_ge hh) hu.2]
    dsimp [extendedSieveF]
    field_simp

theorem published_scaled_upper_monotone {γ : ℝ} {F f : ℝ → ℝ}
    (h : PublishedExtendedSieveForms γ F f) :
    MonotoneOn (fun u => u*F u) (Icc 1 5) := by
  intro u hu v hv huv
  have hh := normalizedSieveNumerator_monotone hu hv huv
  rw [← published_upper_normalization h hu, ← published_upper_normalization h hv] at hh
  exact (div_le_div_iff_of_pos_right (mul_pos (by norm_num) (Real.exp_pos γ))).mp hh

theorem published_upper_extended_strictAnti {γ : ℝ} {F f : ℝ → ℝ}
    (h : PublishedExtendedSieveForms γ F f) : StrictAntiOn F (Icc 3 5) := by
  intro u hu v hv huv
  rw [h.upper_extended u hu.1 hu.2, h.upper_extended v hv.1 hv.2]
  exact mul_lt_mul_of_pos_left (extendedSieveF_strictAnti hu hv huv)
    (mul_pos (by norm_num) (Real.exp_pos γ))

theorem published_upper_grid_bounds {γ u : ℝ} {F f : ℝ → ℝ} {n : ℕ}
    (h : PublishedExtendedSieveForms γ F f) (hu : 3 < u) (hu5 : u ≤ 5) (hn : 0 < n) :
    2*Real.exp γ*(sieveNumeratorLeft u n/u) < F u ∧
    F u < 2*Real.exp γ*(sieveNumeratorRight u n/u) := by
  rw [h.upper_extended u hu.le hu5]
  have hh := sieveNumerator_grid_bounds hu hu5 hn
  have hu0 : 0 < u := by linarith
  have hpos := mul_pos (show (0:ℝ)<2 by norm_num) (Real.exp_pos γ)
  exact ⟨mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hh.1 hu0) hpos,
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hh.2 hu0) hpos⟩

theorem published_lower_grid_bounds {γ s : ℝ} {F f : ℝ → ℝ} {n : ℕ}
    (h : PublishedExtendedSieveForms γ F f) (hs : 4 < s) (hs6 : s ≤ 6) (hn : 0 < n) :
    2*Real.exp γ*sievefRight s n < f s ∧ f s < 2*Real.exp γ*sievefLeft s n := by
  rw [h.lower_extended s hs.le hs6]
  have hh := extendedSievef_grid_bounds hs hs6 hn
  have hpos := mul_pos (show (0:ℝ)<2 by norm_num) (Real.exp_pos γ)
  exact ⟨mul_lt_mul_of_pos_left hh.1 hpos, mul_lt_mul_of_pos_left hh.2 hpos⟩

end Subcubic
