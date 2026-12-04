import TwinJacobsthal.Stage1VolterraDensityStep
import TwinJacobsthal.SelbergDivisorBridge

namespace TwinJacobsthal.Stage1

open scoped BigOperators
noncomputable section

theorem divisor_family_le_contour (z x : ℝ) :
    selbergDivisorFamily (strictSievePrimes z) x ⊆
      selbergDivisorFamily (contourPrimeSupport x) x := by
  intro d hd
  obtain ⟨hd,hdX⟩ := mem_selbergDivisorFamily.mp hd
  apply mem_selbergDivisorFamily.mpr
  refine ⟨?_, hdX⟩
  intro p hp
  have hprime (q : ℕ) (hq : q ∈ d) := (mem_strictSievePrimes z q).mp (hd hq)
  have hpD : p ≤ ∏ q ∈ d, q := Nat.le_of_dvd
    (Finset.prod_pos fun q hq => (hprime q hq).1.pos) (Finset.dvd_prod_of_mem _ hp)
  exact mem_contourPrimeSupport.mpr ⟨(hprime p hp).1,(hprime p hp).2.1,
    (show (p:ℝ) ≤ (∏ q ∈ d, q : ℕ) by exact_mod_cast hpD).trans_lt hdX⟩

/-- Below the prime cutoff every divisor admitted by the unrestricted
Selberg sum already uses only the allowed primes. -/
theorem smooth_mass_unrestricted {z x : ℝ} (hx : x ≤ z) :
    stratumSmoothMass z x = sieveV z * G2 x := by
  have hfamily : selbergDivisorFamily (strictSievePrimes z) x =
      selbergDivisorFamily (contourPrimeSupport x) x := by
    apply Finset.Subset.antisymm (divisor_family_le_contour z x)
    intro d hd
    obtain ⟨hd,hdX⟩ := mem_selbergDivisorFamily.mp hd
    apply mem_selbergDivisorFamily.mpr
    refine ⟨?_,hdX⟩
    intro p hp
    obtain ⟨hP,h5,hpx⟩ := mem_contourPrimeSupport.mp (hd hp)
    exact (mem_strictSievePrimes z p).mpr ⟨hP,h5,hpx.trans_le hx⟩
  unfold stratumSmoothMass
  rw [show selbergG2 (strictSievePrimes z) x = selbergG2 (contourPrimeSupport x) x by
    unfold selbergG2 selbergMass
    rw [hfamily], selbergG2_cast_contour]

/-- The unsifted divisor mass is an upper bound even above the
prime cutoff, and both normalized masses are nonnegative. -/
theorem smooth_mass_raw_bounds (z x : ℝ) :
    0 ≤ stratumSmoothMass z x ∧ stratumSmoothMass z x ≤ sieveV z * G2 x := by
  have hv := (sieveV_pos z).le
  constructor
  · apply mul_nonneg hv
    exact Rat.cast_nonneg.mpr (Finset.sum_nonneg fun d hd =>
      (selbergPrimeMass_pos (fun p hp => ((mem_strictSievePrimes z p).mp hp).2.1)
        (mem_selbergDivisorFamily.mp hd).1).le)
  · unfold stratumSmoothMass
    rw [← selbergG2_cast_contour]
    apply mul_le_mul_of_nonneg_left _ hv
    apply Rat.cast_le.mpr
    exact Finset.sum_le_sum_of_subset_of_nonneg (divisor_family_le_contour z x) (fun d hd _ =>
      (selbergPrimeMass_pos (fun p hp => (mem_contourPrimeSupport.mp hp).2.1)
        (mem_selbergDivisorFamily.mp hd).1).le)

/-- Strict cutoffs remain valid when a child exponent is rounded on
both sides. -/
theorem smooth_mass_mono (z : ℝ) : Monotone (stratumSmoothMass z) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (Pass129.G2_mono
    (fun p hp => ((mem_strictSievePrimes z p).mp hp).2.1) hxy)) (sieveV_pos z).le

/-- Exponent coordinates for the Volterra bins. In each bin, the
log-height grows and the divided exponent decreases. -/
theorem volterra_child_coordinates {z u a b : ℝ} {p : ℕ} (hz : 1 < z)
    (ha : 1 ≤ a) (hab : a ≤ b) (hu : b ≤ u)
    (hp : p ∈ Pass126.primeBin (z^a) (z^b)) :
    a*Real.log z ≤ Real.log p ∧ Real.log p < b*Real.log z ∧
      (p:ℝ)^(u/b-1) ≤ z^u/(p:ℝ) ∧ z^u/(p:ℝ) ≤ (p:ℝ)^(u/a-1) := by
  have hz0 := zero_lt_one.trans hz
  have hZ := Real.log_pos hz
  have hA : 0 < a := zero_lt_one.trans_le ha
  have hB := hA.trans_le hab
  have hU : 0 ≤ u := (hB.trans_le hu).le
  obtain ⟨hprime,hlo,hhi⟩ := Pass126.mem_primeBin.mp hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
  have helo := Real.log_le_log (Real.rpow_pos_of_pos hz0 _) hlo
  have hehi := Real.log_lt_log hp0 hhi
  change Real.log (z^a) ≤ Real.log p at helo
  rw [Real.log_rpow hz0] at helo
  rw [Real.log_rpow hz0] at hehi
  refine ⟨helo, hehi, ?_, ?_⟩
  all_goals
    rw [Real.rpow_def_of_pos hp0,Real.rpow_def_of_pos hz0,← Real.exp_log hp0,← Real.exp_sub]
    apply Real.exp_le_exp.mpr
  · rw [Real.log_exp]
    have hh := mul_le_mul_of_nonneg_left hehi.le (div_nonneg hU hB.le)
    have he : (u/b)*(b*Real.log z) = u*Real.log z := by field_simp <;> ring
    rw [he] at hh
    nlinarith only [hh]
  · rw [Real.log_exp]
    have hh := mul_le_mul_of_nonneg_left helo (div_nonneg hU hA.le)
    have he : (u/a)*(a*Real.log z) = u*Real.log z := by field_simp <;> ring
    rw [he] at hh
    nlinarith only [hh]

end
end TwinJacobsthal.Stage1
