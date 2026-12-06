import BrunTitchmarsh.JPrimeLogMoment
import BrunTitchmarsh.JWheelShift

/-! The manuscript's prime-log eta constant, now identified with the actual J sum. -/
namespace BrunTitchmarsh
open Finset Filter Topology

noncomputable def selbergEta (M : ℕ) : ℝ :=
  Real.eulerMascheroniConstant +
    (∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))) +
    ∑ p ∈ M.primeFactors, Real.log p / (p : ℝ)

theorem prime_log_summable :
    Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
  prime_log_hasSum_jConstant_one.summable

theorem jLogShift_eq_selbergEta {M : ℕ} (hM : 0 < M) : jLogShift M = selbergEta M := by
  rw [jLogShift_eq_prime_sum hM, jLogShift_one, jConstant_one_eq_prime_log_sum, selbergEta]
  ring

theorem jLogConstant_eq_density_eta {M : ℕ} (hM : 0 < M) :
    jLogConstant M = density M * selbergEta M := by
  rw [jLogConstant_eq_prime_sum hM, jConstant_one_eq_prime_log_sum, selbergEta]
  ring

theorem jConstant_eq_density_eta_sub_gamma {M : ℕ} (hM : 0 < M) :
    jConstant M = density M * (selbergEta M - Real.eulerMascheroniConstant) := by
  have h := jLogConstant_eq_density_eta hM
  rw [jLogConstant] at h
  nlinarith

theorem selbergEta_mono_dvd {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hd : M ∣ N) :
    selbergEta M ≤ selbergEta N := by
  rw [← jLogShift_eq_selbergEta hM, ← jLogShift_eq_selbergEta hN]
  exact jLogShift_mono_dvd hM hN hd

theorem selbergEta_lcm_210 {k : ℕ} (hk : 0 < k) : selbergEta 210 ≤ selbergEta (Nat.lcm k 210) :=
  selbergEta_mono_dvd (by norm_num) (Nat.lcm_pos hk (by norm_num)) (Nat.dvd_lcm_right k 210)

theorem tendsto_jSum_sub_log_eta {M : ℕ} (hM : 0 < M) :
    Tendsto (fun X : ℝ => jSum M X - density M * Real.log X) atTop
      (𝓝 (density M * selbergEta M)) := by
  rw [← jLogConstant_eq_density_eta hM]
  exact tendsto_jSum_sub_log hM

theorem jSum_210_eta_error_ge_four {X : ℝ} (hX : 4 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * (Real.log X + selbergEta 210)| ≤
      (87 / 20 : ℝ) / Real.sqrt X := by
  have h := jSum_210_log_error hX
  rw [jLogConstant_eq_density_eta (by norm_num), density_210] at h
  convert h using 1
  congr 1
  ring

theorem jSum_210_small {X : ℝ} (hX : 1 ≤ X) (hX4 : X ≤ 4) : jSum 210 X = 1 := by
  have hN1 : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff _).mpr hX
  have hN4 : ⌊X⌋₊ ≤ 4 := by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ X)).trans hX4
  have hs : sieveSupport 210 ⌊X⌋₊ = {1} := by
    ext n
    rw [mem_sieveSupport, mem_singleton]
    constructor
    · rintro ⟨hn, _, hc⟩
      have hn4 : n ≤ 4 := hn.trans hN4
      interval_cases n <;> norm_num at *
    · rintro rfl
      exact ⟨hN1, squarefree_one, Nat.coprime_one_left _⟩
  simp [jSum, hs, selbergJ]

/-- The elementary short range is covered without a numerical eta enclosure. -/
theorem jSum_210_eta_error_le_four {X : ℝ} (hX : 1 ≤ X) (hX4 : X ≤ 4) :
    |jSum 210 X - (8 / 35 : ℝ) * (Real.log X + selbergEta 210)| ≤
      (87 / 20 : ℝ) / Real.sqrt X := by
  have hx0 : 0 < X := by linarith
  have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hx0
  have hs1 : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt X ≤ 2 := by
    have h := Real.sqrt_le_sqrt hX4
    rwa [hs4] at h
  have hsSq := Real.sq_sqrt hx0.le
  have h4 := jSum_210_eta_error_ge_four (X := 4) (by norm_num)
  rw [jSum_210_small (by norm_num) (by norm_num)] at h4
  rw [hs4] at h4
  have hlog0 : 0 ≤ Real.log 4 - Real.log X := sub_nonneg.mpr (Real.log_le_log hx0 hX4)
  have hlog : Real.log 4 - Real.log X ≤ 4 / X - 1 := by
    rw [← Real.log_div (by norm_num) (ne_of_gt hx0)]
    exact Real.log_le_sub_one_of_pos (by positivity)
  rw [jSum_210_small hX hX4]
  calc
    _ = |(1 - (8 / 35 : ℝ) * (Real.log 4 + selbergEta 210)) +
        (8 / 35 : ℝ) * (Real.log 4 - Real.log X)| := by congr 1; ring
    _ ≤ |1 - (8 / 35 : ℝ) * (Real.log 4 + selbergEta 210)| +
        |(8 / 35 : ℝ) * (Real.log 4 - Real.log X)| := abs_add_le _ _
    _ ≤ (87 / 40 : ℝ) + (8 / 35 : ℝ) * (4 / X - 1) := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hlog0)]
      apply add_le_add
      · norm_num at h4 ⊢
        exact h4
      · exact mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ ≤ _ := by
      apply (le_div_iff₀ hs0).mpr
      have hXne := ne_of_gt hx0
      have hid : ((87 / 40 : ℝ) + (8 / 35 : ℝ) * (4 / X - 1)) * Real.sqrt X =
          (87 / 40 - 8 / 35 : ℝ) * Real.sqrt X + (32 / 35 : ℝ) / Real.sqrt X := by
        field_simp
        nlinarith
      rw [hid]
      have hineq : (32 / 35 : ℝ) / Real.sqrt X ≤
          87 / 20 - (87 / 40 - 8 / 35 : ℝ) * Real.sqrt X := by
        apply (div_le_iff₀ hs0).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hs2)
          (show (0 : ℝ) ≤ (87 / 40 - 8 / 35 : ℝ) * Real.sqrt X - 16 / 35 by linarith)]
      linarith

/-- The manuscript's eta-centered analytic J envelope, with a stronger error coefficient. -/
theorem jSum_210_eta_error {X : ℝ} (hX : 1 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * (Real.log X + selbergEta 210)| ≤
      (87 / 20 : ℝ) / Real.sqrt X := by
  rcases le_total X 4 with h | h
  · exact jSum_210_eta_error_le_four hX h
  · exact jSum_210_eta_error_ge_four h

theorem jSum_210_eta_lower {X : ℝ} (hX : 1 ≤ X) :
    (8 / 35 : ℝ) * (Real.log X + selbergEta 210) - (87 / 20 : ℝ) / Real.sqrt X ≤ jSum 210 X := by
  have h := (abs_le.mp (jSum_210_eta_error hX)).1
  linarith

theorem jSum_210_eta_error_manuscript {X : ℝ} (hX : 1 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * (Real.log X + selbergEta 210)| ≤
      (49611 / 10000 : ℝ) / Real.sqrt X :=
  (jSum_210_eta_error hX).trans
    (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg X))

end BrunTitchmarsh
