import BrunTitchmarsh.ProgressionNormalization
import BrunTitchmarsh.ProgressionEulerProduct
import BrunTitchmarsh.Asymptotic210Parameters

/-! The progression constants as defined by the manuscript's reference calculation. -/
namespace BrunTitchmarsh

theorem density_le_one (k : ℕ) : density k ≤ 1 := by
  rw [density_eq_totient]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le k) (by positivity)

theorem wheelRhoReal_divisor_210_le {Q : ℕ} (hQ : 0 < Q) (hd : Q ∣ 210) :
    wheelRhoReal Q ≤ (106 : ℝ)/35 := by
  by_cases h1 : Q = 1
  · subst Q
    rw [discrepancyTable_one.2.2]
    norm_num
  · apply (intervalError_uniform_strict_iff (by omega : 2 ≤ Q) _).mp
    intro α β hα hab
    exact interval_discrepancy_divisor_210 hQ hd hα (hα.trans hab)

noncomputable def normalizedUpsilonDensity (M : ℕ) : ℝ := upsilonDensity M / density M

theorem normalizedUpsilonDensity_eq {M : ℕ} (hM : 0 < M) :
    normalizedUpsilonDensity M = (15 / Real.pi^2)*inverseSquareEulerFactor M := by
  have hd := (density_pos hM).ne'
  unfold normalizedUpsilonDensity upsilonDensity inverseSquareEulerFactor
  field_simp <;> ring

theorem normalizedUpsilonDensity_pos {M : ℕ} (hM : 0 < M) :
    0 < normalizedUpsilonDensity M := by
  rw [normalizedUpsilonDensity_eq hM]
  exact mul_pos (by positivity) (inverseSquareEulerFactor_pos M)

theorem normalizedUpsilonDensity_antitone_dvd {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hd : M ∣ N) : normalizedUpsilonDensity N ≤ normalizedUpsilonDensity M := by
  rw [normalizedUpsilonDensity_eq hM, normalizedUpsilonDensity_eq hN]
  exact mul_le_mul_of_nonneg_left (inverseSquareEulerFactor_antitone_dvd hN hd) (by positivity)

noncomputable def progressionB (k : ℕ) : ℝ :=
  wheelRhoReal (progressionWheel k) * (normalizedUpsilonDensity (progressionModulus k))^2

noncomputable def progressionAsymptoticShift (k : ℕ) : ℝ :=
  2*selbergEta (progressionModulus k) - Real.log (2*progressionB k) - 1

theorem progressionB_pos {k : ℕ} (hk : 0 < k) : 0 < progressionB k :=
  mul_pos (wheelRhoReal_pos (progressionWheel_pos k))
    (sq_pos_of_pos (normalizedUpsilonDensity_pos (progressionModulus_pos hk)))

theorem progressionB_le_base {k : ℕ} (hk : 0 < k) : progressionB k ≤ selbergB210 := by
  have ha := normalizedUpsilonDensity_pos (progressionModulus_pos hk)
  have hab := normalizedUpsilonDensity_antitone_dvd (by norm_num) (progressionModulus_pos hk)
    (dvd_progressionModulus k)
  have hs : (normalizedUpsilonDensity (progressionModulus k))^2 ≤
      (normalizedUpsilonDensity 210)^2 := by nlinarith
  have hr := wheelRhoReal_divisor_210_le (progressionWheel_pos k) (progressionWheel_dvd k)
  have h := mul_le_mul hr hs (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 106/35)
  simpa only [progressionB, selbergB210, normalizedUpsilonDensity, density_210] using h

theorem progressionB_one : progressionB 1 = selbergB210 := by
  have hq : progressionWheel 1 = 210 := by norm_num [progressionWheel]
  have hm : progressionModulus 1 = 210 := by norm_num [progressionModulus]
  rw [progressionB, hq, hm, discrepancyTable_210.2.2]
  simp only [selbergB210, normalizedUpsilonDensity, density_210]

theorem progressionAsymptoticShift_one : progressionAsymptoticShift 1 = selbergAsymptoticShift210 := by
  have hm : progressionModulus 1 = 210 := by norm_num [progressionModulus]
  rw [progressionAsymptoticShift, hm, progressionB_one]
  rfl

theorem progressionAsymptoticShift_ge_base {k : ℕ} (hk : 0 < k) :
    selbergAsymptoticShift210 ≤ progressionAsymptoticShift k := by
  have he := progressionModulus_eta_lower hk
  have hb := progressionB_pos hk
  have hl := Real.log_le_log (by positivity : 0 < 2*progressionB k)
    (mul_le_mul_of_nonneg_left (progressionB_le_base hk) (by norm_num : (0 : ℝ) ≤ 2))
  unfold progressionAsymptoticShift selbergAsymptoticShift210
  linarith

theorem progressionAsymptoticShift_ge_one {k : ℕ} (hk : 0 < k) :
    progressionAsymptoticShift 1 ≤ progressionAsymptoticShift k := by
  rw [progressionAsymptoticShift_one]
  exact progressionAsymptoticShift_ge_base hk

theorem progressionAsymptoticShift_lower {k : ℕ} (hk : 0 < k) :
    (24263 : ℝ)/10000 ≤ progressionAsymptoticShift k :=
  selbergAsymptoticShift210_lower.trans (progressionAsymptoticShift_ge_base hk)

end BrunTitchmarsh
