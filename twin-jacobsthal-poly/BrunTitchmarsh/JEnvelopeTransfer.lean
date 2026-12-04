import BrunTitchmarsh.LargeWheelUpsilonErrors

/-! Transfer square-root count errors to eta-centered J envelopes, including
an elementary extension over the small real range for wheels divisible by six. -/
namespace BrunTitchmarsh
open Finset
set_option Elab.async false

/-- The exact floor-dependent eta-centered envelope. -/
theorem jSum_eta_error_floor_of_count {M : ℕ} (hM : 0 < M) {K : ℝ}
    (hK : 0 ≤ K)
    (hE : ∀ X : ℝ, 0 ≤ X → |jCount M X-density M*X| ≤ K*Real.sqrt X)
    {X : ℝ} (hX : 1 ≤ X) :
    |jSum M X-density M*(Real.log X+selbergEta M)| ≤
      3*K/Real.sqrt ⌊X⌋₊+density M/(⌊X⌋₊ : ℝ) := by
  have h := jSum_log_error_floor hK
    (fun n _ => hE n (Nat.cast_nonneg n)) hX
  rw [jLogConstant_eq_density_eta hM] at h
  convert h using 1
  congr 1
  ring

/-- A convenient floor-free coefficient for every real X >= 4. -/
theorem jSum_eta_error_ge_four_of_count {M : ℕ} (hM : 0 < M) {K C : ℝ}
    (hK : 0 ≤ K)
    (hE : ∀ X : ℝ, 0 ≤ X → |jCount M X-density M*X| ≤ K*Real.sqrt X)
    (hC : (7/2 : ℝ)*K+(2/3 : ℝ)*density M ≤ C)
    {X : ℝ} (hX : 4 ≤ X) :
    |jSum M X-density M*(Real.log X+selbergEta M)| ≤ C/Real.sqrt X := by
  have h := jSum_eta_error_floor_of_count hM hK hE (by linarith : 1 ≤ X)
  have hn0 : (0 : ℝ) < ⌊X⌋₊ := by
    have hf := Nat.lt_floor_add_one X
    linarith
  have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have ht0 : 0 < Real.sqrt ⌊X⌋₊ := Real.sqrt_pos.mpr hn0
  have hr : Real.sqrt X/Real.sqrt ⌊X⌋₊ ≤ (7/6 : ℝ) :=
    (div_le_iff₀ ht0).mpr (sqrt_floor_comparison hX)
  have hr' := sqrt_div_floor_le hX
  apply h.trans
  apply (le_div_iff₀ hs0).mpr
  calc
    _ = 3*K*(Real.sqrt X/Real.sqrt ⌊X⌋₊)+
        density M*(Real.sqrt X/(⌊X⌋₊ : ℝ)) := by ring
    _ ≤ 3*K*(7/6)+density M*(2/3) :=
      add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
        (mul_le_mul_of_nonneg_left hr' (density_nonneg M))
    _ ≤ C := by nlinarith

/-- If no nontrivial residue survives below five, the J sum is exactly one. -/
theorem jSum_small_of_six_dvd {M : ℕ} (hM : 6 ∣ M)
    {X : ℝ} (hX : 1 ≤ X) (hX4 : X ≤ 4) : jSum M X = 1 := by
  have hN1 : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff _).mpr hX
  have hN4 : ⌊X⌋₊ ≤ 4 := by
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ X)).trans hX4
  have hs : sieveSupport M ⌊X⌋₊ = {1} := by
    ext n
    rw [mem_sieveSupport, mem_singleton]
    constructor
    · rintro ⟨hn, _, hc⟩
      have hn4 : n ≤ 4 := hn.trans hN4
      have hc6 : n.Coprime 6 := hc.of_dvd_right hM
      interval_cases n <;> norm_num at hc6 ⊢
    · rintro rfl
      exact ⟨hN1, squarefree_one, Nat.coprime_one_left _⟩
  simp [jSum, hs, selbergJ]

/-- An endpoint estimate extends over [1,4] when the coefficient is at least 6 rho. -/
theorem log_error_extend_down_to_one {ρ C η X : ℝ} (hρ : 0 ≤ ρ)
    (hC : 6*ρ ≤ C) (h4 : |1-ρ*(Real.log 4+η)| ≤ C/2)
    (hX : 1 ≤ X) (hX4 : X ≤ 4) :
    |1-ρ*(Real.log X+η)| ≤ C/Real.sqrt X := by
  have hx0 : 0 < X := by linarith
  have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hx0
  have hs1 : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt X ≤ 2 := by
    have h := Real.sqrt_le_sqrt hX4
    rwa [hs4] at h
  have hsSq := Real.sq_sqrt hx0.le
  have hlog0 : 0 ≤ Real.log 4-Real.log X :=
    sub_nonneg.mpr (Real.log_le_log hx0 hX4)
  have hlog : Real.log 4-Real.log X ≤ 4/X-1 := by
    rw [← Real.log_div (by norm_num) (ne_of_gt hx0)]
    exact Real.log_le_sub_one_of_pos (by positivity)
  calc
    _ = |(1-ρ*(Real.log 4+η))+ρ*(Real.log 4-Real.log X)| := by congr 1; ring
    _ ≤ |1-ρ*(Real.log 4+η)|+|ρ*(Real.log 4-Real.log X)| := abs_add _ _
    _ ≤ C/2+ρ*(4/X-1) := by
      rw [abs_of_nonneg (mul_nonneg hρ hlog0)]
      exact add_le_add h4 (mul_le_mul_of_nonneg_left hlog hρ)
    _ ≤ _ := by
      apply (le_div_iff₀ hs0).mpr
      have hXne := ne_of_gt hx0
      have hid : (C/2+ρ*(4/X-1))*Real.sqrt X =
          (C/2-ρ)*Real.sqrt X+4*ρ/Real.sqrt X := by
        field_simp
        nlinarith
      rw [hid]
      have ha : 0 ≤ C/2-ρ := by linarith
      have hi : 0 ≤ (C/2-ρ)*Real.sqrt X-2*ρ := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hs1)]
      have hineq : 4*ρ/Real.sqrt X ≤ C-(C/2-ρ)*Real.sqrt X := by
        apply (div_le_iff₀ hs0).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hs2) hi]
      linarith

/-- All-real transfer for a wheel divisible by six; no numerical eta enclosure is needed. -/
theorem jSum_eta_error_of_count {M : ℕ} (hM : 0 < M) (h6 : 6 ∣ M) {K C : ℝ}
    (hK : 0 ≤ K)
    (hE : ∀ X : ℝ, 0 ≤ X → |jCount M X-density M*X| ≤ K*Real.sqrt X)
    (hC : (7/2 : ℝ)*K+(2/3 : ℝ)*density M ≤ C)
    (hsmall : 6*density M ≤ C) {X : ℝ} (hX : 1 ≤ X) :
    |jSum M X-density M*(Real.log X+selbergEta M)| ≤ C/Real.sqrt X := by
  by_cases h4 : X ≤ 4
  · have h := jSum_eta_error_ge_four_of_count hM hK hE hC (X := 4) (by norm_num)
    rw [jSum_small_of_six_dvd h6 (by norm_num) (by norm_num)] at h
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs4] at h
    rw [jSum_small_of_six_dvd h6 hX h4]
    exact log_error_extend_down_to_one (density_nonneg M) hsmall h hX h4
  · exact jSum_eta_error_ge_four_of_count hM hK hE hC (by linarith)

end BrunTitchmarsh
