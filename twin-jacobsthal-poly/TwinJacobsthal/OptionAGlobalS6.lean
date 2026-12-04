import TwinJacobsthal.Stage1Fifth54Applications
import TwinJacobsthal.Pass212DensityCoverage

namespace TwinJacobsthal.OptionA

open Pass128 Stage1

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def fCertSix : ℚ := 1 / 1000000

def rhoCertMinusSix : ℚ := 2 ^ 390

def ratioSupSix : ℚ := rhoCertMinusSix / fCertSix

def primeConstantSix : ℚ := 6 * ratioSupSix + 6 / 19 ^ 6

private def rayStart : ℝ := 2 ^ (78 : ℕ)

private theorem log_rayStart : 54 ≤ Real.log rayStart ∧ Real.log rayStart ≤ 78 := by
  unfold rayStart
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem two_le_log {z : ℝ} (hz : 19 ≤ z) : 2 ≤ Real.log z := by
  have h16 : Real.log ((2:ℝ)^4) ≤ Real.log z := Real.log_le_log (by positivity) (by norm_num; linarith)
  rw [Real.log_pow] at h16
  norm_num only [Nat.cast_ofNat] at h16
  linarith [Real.log_two_gt_d9]

private theorem extend_count {z y : ℝ} (hzy : z ≤ y) (B : ℕ → Finset ℕ) (L : ℕ) :
    strictIntervalCount y (fun p => if p ∈ strictSievePrimes z then B p else ∅) L =
      strictIntervalCount z B L := by
  classical
  have hsub : strictSievePrimes z ⊆ strictSievePrimes y := by
    intro p hp
    obtain ⟨hp, h5, hpz⟩ := (mem_strictSievePrimes z p).mp hp
    exact (mem_strictSievePrimes y p).mpr ⟨hp, h5, hpz.trans_le hzy⟩
  unfold strictIntervalCount
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ht, h⟩
    exact ⟨ht, fun p hp => by simpa only [if_pos hp] using h p (hsub hp)⟩
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun p _ => ?_⟩
    by_cases hp : p ∈ strictSievePrimes z
    · simpa only [if_pos hp] using h p hp
    · simp [hp]

/-- Keep the certified tail and extend the assignment to the ray cutoff for smaller inputs. -/
theorem strict_interval_count_six {z : ℝ} (hz : 19 ≤ z) (B : ℕ → Finset ℕ) (L : ℕ)
    (hB : ∀ p ∈ strictSievePrimes z, ∀ t ∈ B p, t < p)
    (hCard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) :
    (L:ℝ) * sieveV z * fCertSix - (rhoCertMinusSix:ℝ) * z^6 / (Real.log z)^2 ≤
      strictIntervalCount z B L := by
  classical
  let y := max z rayStart
  let A : ℕ → Finset ℕ := fun p => if p ∈ strictSievePrimes z then B p else ∅
  have hzy : z ≤ y := le_max_left _ _
  have hyZ : rayStart ≤ y := le_max_right _ _
  have hy : 1009 ≤ y := (show (1009:ℝ) ≤ rayStart by norm_num [rayStart]).trans hyZ
  have hZ0 : 0 < rayStart := by unfold rayStart; positivity
  have hlogy : 54 ≤ Real.log y := log_rayStart.1.trans (Real.log_le_log hZ0 hyZ)
  have hz0 : 0 < z := by linarith
  have hy0 : 0 < y := hz0.trans_le hzy
  have hf0 : (0:ℝ) ≤ (fCertSix:ℝ) := by norm_num [fCertSix]
  have hrho0 : (0:ℝ) ≤ (rhoCertMinusSix:ℝ) := by norm_num [rhoCertMinusSix]
  have hlogz := two_le_log hz
  have hlogzy := Real.log_le_log hz0 hzy
  have hzySq : (Real.log z)^2 ≤ (Real.log y)^2 := by nlinarith only [hlogzy, hlogy, hlogz]
  have hySq : 0 < (Real.log y)^2 := by positivity
  have hzSq : 0 < (Real.log z)^2 := sq_pos_of_pos (by linarith)
  have hD := (Pass212.sieve_density_lemma_3_2 hz).1.2
  have hv0 := sieveV_pos z
  have hv1 : sieveV z ≤ 1 := by
    have hSq : (3:ℝ) ≤ (Real.log z)^2 := by nlinarith only [hlogz]
    have hh := mul_le_mul_of_nonneg_left hSq hv0.le
    nlinarith only [hD, hh]
  have hAb : ∀ p ∈ strictSievePrimes y, ∀ t ∈ A p, t < p := by
    intro p _ t ht
    by_cases hp : p ∈ strictSievePrimes z
    · exact hB p hp t (by simpa only [A, if_pos hp] using ht)
    · simp [A, hp] at ht
  have hAc : ∀ p ∈ strictSievePrimes y, (A p).card ≤ 2 := by
    intro p _
    by_cases hp : p ∈ strictSievePrimes z
    · simpa only [A, if_pos hp] using hCard p hp
    · simp [A, hp]
  have hcount : (9/1000:ℝ)*((L:ℝ)-(688/600:ℝ)*y^5)/(Real.log y)^2 ≤ strictIntervalCount y A L := by
    by_cases hL : (688/600:ℝ)*y^5 ≤ L
    · exact priority_two_fifth_54_ray_count hy hlogy A L hL hAb hAc
    · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr (le_of_not_ge hL))) hySq.le).trans (Nat.cast_nonneg _)
  have hf : (fCertSix:ℝ)*sieveV z ≤ (9/1000:ℝ)/(Real.log y)^2 := by
    apply (le_div_iff₀ hySq).mpr
    by_cases h : rayStart ≤ z
    · rw [show y = z by exact max_eq_left h]
      have h' := mul_le_mul_of_nonneg_left hD hf0
      nlinarith only [h', show (fCertSix:ℝ)*(2518824/1000000:ℝ) ≤ 9/1000 by norm_num [fCertSix]]
    · have hh : y = rayStart := max_eq_right (le_of_not_ge h)
      have hp : (Real.log y)^2 ≤ (78:ℝ)^2 := by
        have hl : Real.log y ≤ 78 := hh.symm ▸ log_rayStart.2
        nlinarith only [hlogy, hl]
      calc
        _ ≤ ((fCertSix:ℝ)*1)*78^2 := by
          apply mul_le_mul _ hp hySq.le (mul_nonneg hf0 zero_le_one)
          exact mul_le_mul_of_nonneg_left hv1 hf0
        _ ≤ _ := by norm_num [fCertSix]
  have hyPow : y^5 ≤ (rhoCertMinusSix:ℝ)*z^6 := by
    have hz1 : 1 ≤ z := by linarith
    have hr : (1:ℝ) ≤ rhoCertMinusSix := by norm_num [rhoCertMinusSix]
    by_cases h : rayStart ≤ z
    · rw [show y = z by exact max_eq_left h]
      calc
        _ ≤ z^6 := pow_le_pow_right₀ hz1 (by decide)
        _ = 1*z^6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
    · rw [show y = rayStart by exact max_eq_right (le_of_not_ge h)]
      have hEq : rayStart^5 = (rhoCertMinusSix:ℝ) := by norm_num [rayStart, rhoCertMinusSix]
      rw [hEq]
      have hPow : (1:ℝ) ≤ z^6 := one_le_pow₀ hz1
      exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hPow hrho0)
  have he : (9/1000:ℝ)*(688/600:ℝ)*y^5/(Real.log y)^2 ≤
      (rhoCertMinusSix:ℝ)*z^6/(Real.log z)^2 := by
    apply (div_le_div_iff₀ hySq hzSq).mpr
    have hm : (9/1000:ℝ)*(688/600:ℝ)*y^5 ≤ (rhoCertMinusSix:ℝ)*z^6 :=
      ((mul_le_mul_of_nonneg_right (by norm_num : (9/1000:ℝ)*(688/600:ℝ) ≤ 1)
        (by positivity : 0 ≤ y^5)).trans (by simpa only [one_mul] using hyPow))
    exact mul_le_mul hm hzySq hzSq.le (mul_nonneg hrho0 (pow_nonneg hz0.le _))
  have hmain := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg L : (0:ℝ) ≤ L)
  rw [extend_count hzy B L] at hcount
  calc
    _ ≤ (9/1000:ℝ)*((L:ℝ)-(688/600:ℝ)*y^5)/(Real.log y)^2 := by
      rw [mul_sub, sub_div]
      exact sub_le_sub (by simpa only [mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using hmain)
        (by simpa only [mul_assoc] using he)
    _ ≤ _ := hcount

theorem ratio_six_upper {z : ℝ} (hz : 19 ≤ z) :
    (rhoCertMinusSix:ℝ) / (fCertSix * sieveV z * (Real.log z)^2) ≤ ratioSupSix := by
  have hf : (0:ℝ) < fCertSix := by norm_num [fCertSix]
  have h := (Pass100.lower_both_global hz).1
  have hd : (1:ℝ) ≤ sieveV z * (Real.log z)^2 := by linarith
  have hd' : (fCertSix:ℝ) ≤ fCertSix * sieveV z * (Real.log z)^2 := by
    simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hd hf.le
  have hrho0 : (0:ℝ) ≤ (rhoCertMinusSix:ℝ) := by norm_num [rhoCertMinusSix]
  rw [ratioSupSix, Rat.cast_div]
  exact div_le_div_of_nonneg_left hrho0 hf hd'

end
end TwinJacobsthal.OptionA
