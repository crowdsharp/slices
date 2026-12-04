import Origin104
import Bins104
import Decay99
import Mass99

namespace TwinBrunSieve.Certificate104
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
open Certificate76 Certificate90Fourier Certificate97 MeasureTheory Set Filter Topology
open scoped BigOperators
theorem finite_extra_lower (hcodes : (∑ i ∈ Finset.range 511, code104 (i+2))=888537341) {Q : ℝ} (hQ : 10^23≤Q) (hl : 3≤Real.log Q) :
    (88853/100000)*actualSieveA2*(2*Real.log Q-9/2) ≤ finiteExtraMass Q := by
  let B := actualSieveA2*(2*Real.log Q-9/2)
  have hB : 0≤B := mul_nonneg laurent_leading_coefficient_pos.le (by linarith)
  have hc := congrArg (fun n : ℕ => (n:ℝ)) hcodes
  push_cast at hc
  have hsum : 88853/100000 ≤ ∑ i ∈ Finset.range 511, (code104 (i+2):ℝ)/10^9 := by
    rw [← Finset.sum_div,hc]; norm_num
  calc
    _ = (88853/100000)*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hB
    _ = ∑ i ∈ Finset.range 511, (code104 (i+2):ℝ)/10^9*B := Finset.sum_mul ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (Certificate99.finite_band_mass hQ hl (Finset.mem_range.mp hi))
        (show 0≤finiteGain (i+2) by unfold finiteGain; positivity)
      apply le_trans _ h
      apply le_of_eq
      change _ = finiteGain (i+2)*(B/((i:ℝ)+2))
      unfold finiteGain; push_cast; field_simp; ring

theorem finite_denominator (hcodes : (∑ i ∈ Finset.range 511, code104 (i+2))=888537341) {y : ℝ} (hy : 0<y) (hl : 32768≤Real.log y) :
    Real.log y*(Real.log y+25601/2000) ≤ (4/actualSieveA2)*
      (weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y)) := by
  let l := Real.log y
  let t := Real.log (regularQ y)
  have hl' : 32768≤l := hl
  have ht : l/2-337/1000≤t := by
    dsimp only [l,t]; rw [regularQ_log hy]; linarith only [finite_kernel_inputs.1]
  have hQ := cutoff_large hy hl
  have hb := Certificate99.finite_base_lower (by linarith only [hQ] : 10^19≤regularQ y)
  have he := finite_extra_lower hcodes hQ (show 3≤t by linarith)
  have ha : 0<actualSieveA2 := laurent_leading_coefficient_pos
  have hnum : l*(l+25601/2000) ≤ 4*((t^2+5298/1000*t-7/2)+88853/100000*(2*t-9/2)) := by
    have hsq := pow_le_pow_left₀ (by linarith only [hl'] : 0≤l/2-337/1000) ht 2
    nlinarith only [hsq,ht,hl']
  have h' := mul_le_mul_of_nonneg_left hnum ha.le
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  change actualSieveA2*(t^2+5298/1000*t-7/2) ≤ _ at hb
  change 88853/100000*actualSieveA2*(2*t-9/2) ≤ _ at he
  change l*(l+25601/2000)*actualSieveA2 ≤ _
  linarith only [h',hb,he]

open Filter Topology Certificate76
open scoped BigOperators
open private center_mod_sifted from Pass90FullWindow

theorem finite_denominator_times_count {x y : ℝ} (hy : 0<y) (hQ : 3≤regularQ y)
    (hn : (twinPrimeInterval x y).Nonempty) (hd : twinDiscrepancy x y ≤ 24879/1000000000) (hk : cutoffFraction x y (regularQ y) ≤ 1/1000000) :
    let T := ((centers x y (regularQ y)).card:ℝ)
    T^2/(y/6)*(weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y)) ≤ T := by
  intro T
  let Q := regularQ y
  let S := centers x y Q
  let W := finiteWeight Q
  have hg := weighted_farey_energy (by linarith : 1≤regularQ y) S (center_mod_sifted hQ)
  rw [← finite_weight_sum (regularQ_positive hy).le,Finset.mul_sum]
  apply le_trans _ hg
  apply Finset.sum_le_sum
  intro j _
  have h := finite_origin_energy hy hQ hn hd hk j.property
  have hh := mul_le_mul_of_nonneg_left h (fiveRoughSieve_positive_on_moduli j.property).le
  change T^2/(y/6)*((fiveRoughSieve j.val:ℝ)*W j.val) ≤ _
  rw [mul_left_comm]
  exact hh

theorem finite_sifted_bound {x y : ℝ} (hy : 0<y) (hQ : 3≤regularQ y) (hn : (twinPrimeInterval x y).Nonempty) (hd : twinDiscrepancy x y ≤ 24879/1000000000) (hk : cutoffFraction x y (regularQ y) ≤ 1/1000000)
    {D : ℝ} (hD : 0<D) (hcert : D≤(4/actualSieveA2)*(weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y))) :
    ((centers x y (regularQ y)).card:ℝ) ≤ 8*twinConstant*y/D := by
  let T := ((centers x y (regularQ y)).card:ℝ)
  have hC := twinConstant_pos
  let Y := y/6
  let J := weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y)
  have hY : 0<Y := div_pos hy (by norm_num)
  have ha : 0<actualSieveA2 := laurent_leading_coefficient_pos
  have hscale : 4/actualSieveA2=48*twinConstant := by
    rw [actualSieveA2,laurent_leading_coefficient]; simp [div_eq_mul_inv] <;> ring
  have hmain : D ≤ (48*twinConstant)*J := by
    rwa [← hscale]
  have hcount := finite_denominator_times_count hy hQ hn hd hk
  change T^2/Y*J ≤ T at hcount
  by_cases hz : T=0
  · change T≤_; rw [hz]; positivity
  · have hT := lt_of_le_of_ne (show 0≤T from Nat.cast_nonneg _) (Ne.symm hz)
    have hprod : T*J≤Y := by
      apply (le_of_mul_le_mul_left (a:=T) _ hT)
      have hh := mul_le_mul_of_nonneg_right hcount hY.le
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hY.ne'] at hh
      nlinarith only [hh]
    apply (le_div_iff₀ hD).mpr
    have h1 := mul_le_mul_of_nonneg_left hmain hT.le
    have h2 := mul_le_mul_of_nonneg_left hprod (show 0≤48*twinConstant by positivity)
    dsimp [Y] at h2
    change T*D ≤ _
    calc
      _ ≤ T*(48*twinConstant*J) := h1
      _ = 48*twinConstant*(T*J) := by ring
      _ ≤ _ := h2
      _ = _ := by ring

end TwinBrunSieve.Certificate104
