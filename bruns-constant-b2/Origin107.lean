import Weights107
import Window107
import Geometry102
import Scale107

namespace TwinBrunSieve.Certificate107
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
open Certificate76 Certificate90Fourier Certificate97 Certificate98 MeasureTheory Set Filter Topology
open scoped BigOperators
open private center_span_members center_subset_card from Pass90FullWindow
theorem finite_origin_energy {x y : ℝ} (hy : 0<y) (hQ3 : 3≤regularQ y) (hs : (twinPrimeInterval x y).Nonempty)
    (hd : twinDiscrepancy x y ≤ 744132/1000000000)
    (hk : cutoffFraction x y (regularQ y) ≤ 1/1000000)
    {q : ℕ} (hq : q∈fiveRoughModuli (regularQ y)) :
    ((centers x y (regularQ y)).card:ℝ)^2/(y/6)*finiteWeight (regularQ y) q ≤
      originEnergy (centers x y (regularQ y)) (fareyRadiusStar (regularQ y) q) := by
  classical
  let Q := regularQ y
  let Y := y/6
  let v := (q:ℝ)/Q
  let S := centers x y Q
  let Z := ((twinPrimeInterval x y).card:ℝ)
  let T := (S.card:ℝ)
  let r := fareyRadiusStar Q q
  have hQ : 0<Q := regularQ_positive hy
  have hY : 0<Y := div_pos hy (by norm_num)
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (mem_fiveRoughModuli.mp hq).1
  have hq0 := zero_lt_one.trans_le hq1
  have hcut := fiveRoughModuli_le_cutoff hQ.le hq
  have hv : v∈Icc (0:ℝ) 1 := ⟨div_nonneg hq0.le hQ.le,(div_le_one hQ).mpr hcut⟩
  have hYeq : 16/49*Q^2=Y := regularQ_sq hy.le
  have hr : 0<r := fareyRadiusStar_pos hq0 hcut
  have hr' : r≤1/2 := by linarith only [fareyRadiusStar_double_le_one hq1 hcut]
  have hb : T^2/Y*linearWeight regularTheta v ≤ originEnergy S r := by
    have hm := vaaler_origin_energy hY.le hr hr' S (center_span_members hQ3)
    have h := regular_weight_exact hQ hq0 hcut
    rw [hYeq] at h
    change T^2/Y*linearWeight regularTheta ((q:ℝ)/Q) ≤ _
    rw [← h]
    convert hm using 1
    dsimp only [r,T]
    field_simp [hY.ne'] <;> ring
  have hT : 0≤T := Nat.cast_nonneg _
  have hscale := div_nonneg (sq_nonneg T) hY.le
  change T^2/Y * (linearWeight regularTheta v + ∑ i ∈ Finset.range 511, finiteGain (i+2)*Certificate99.binWeight Q i q) ≤ _
  by_cases existsBin : ∃ i∈Finset.range 511, Certificate99.binLower i<v ∧ v≤Certificate99.binUpper i
  · obtain ⟨i,hi,hl,hu⟩ := existsBin
    have hsingle : (∑ k ∈ Finset.range 511, finiteGain (k+2)*Certificate99.binWeight Q k q) = finiteGain (i+2) := by
      rw [Finset.sum_eq_single i,Certificate99.binWeight_as_indicator hQ,if_pos ⟨hl,hu⟩,mul_one]
      · intro j hj hne
        rw [Certificate99.binWeight_as_indicator hQ,if_neg (fun h => hne (Certificate99.bin_disjoint h ⟨hl,hu⟩)),mul_zero]
      · exact fun h => False.elim (h hi)
    rw [hsingle]
    have hi' := Finset.mem_range.mp hi
    have jL : 2 ≤ i+2 := by omega
    have jU : i+2≤512 := by omega
    let A : ℝ := cap107 (i+2)
    obtain ⟨hAng,_⟩ := Certificate102.angularCap_bounds (i+2)
    have haeq : A=min (30) (angularCap (i+2):ℝ) := by simp [A,cap107]
    have hA : 0≤A := by rw [haeq]; exact le_min (by norm_num) hAng
    have hA4 : A≤30 := by rw [haeq]; exact min_le_left _ _
    have hAng' : A≤angularCap (i+2) := by rw [haeq]; exact min_le_right _ _
    have hu' : v≤((i+2:ℕ):ℝ)/512 := by simpa only [Certificate99.binUpper,Nat.cast_add,Nat.cast_ofNat] using hu
    have fit := Certificate102.angularCap_fit hQ hq0 (v:=v) rfl jL jU hu'
    rw [hYeq] at fit
    have hfit : A/angularScale y≤r := by
      apply (div_le_iff₀ (show 0<angularScale y by unfold angularScale; positivity)).2
      exact hAng'.trans (by simpa only [angularScale,mul_comm r,mul_assoc] using fit)
    have hpeak := Certificate107.quartic_mixed_window_lower (m:=24) hy hQ3 hs hA (by norm_num; linarith : A≤4*(24:ℝ)+3) hfit hr'
    have hz : T≤Z := by
      dsimp [T,S,Z,Q]; rw [center_subset_card hy hQ3]
      exact_mod_cast Finset.card_le_card (show largeTwinPrimeInterval x y (regularQ y)⊆twinPrimeInterval x y
        from fun p hp => (mem_largeTwinPrimeInterval.mp hp).1)
    have hg := finite_gain_round_down (j:=i+2) (by omega)
    simp only [Rat.cast_min,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one] at hg
    have hl' : (((i+2-1:ℕ):ℝ)/512)=Certificate99.binLower i := by simp [Certificate99.binLower]
    rw [hl'] at hg
    have hweight := regular_weight_antitone (a:=Certificate99.binLower i) (by unfold Certificate99.binLower; positivity) hl.le
    have hwb := (linearWeight_bounds (by norm_num : 0<regularTheta) (by norm_num) hv).1.le
    by_cases hzero : Certificate102.peakPrimitive 24 A/(31416/10000)-(min (A^2) ((8/3)*A+5/3)*(744132/1000000000)+2*A*(1/1000000))/(314159/100000)-linearWeight regularTheta (Certificate99.binLower i)≤0
    · rw [max_eq_left hzero] at hg
      apply le_trans _ hb
      apply mul_le_mul_of_nonneg_left _ hscale
      linarith only [hg]
    · rw [max_eq_right (le_of_not_ge hzero)] at hg
      have hpos : 0≤Certificate102.peakPrimitive 24 A := by
        by_contra! hneg
        have hh := div_nonpos_of_nonpos_of_nonneg hneg.le (by norm_num : (0:ℝ)≤31416/10000)
        linarith only [hh,lt_of_not_ge hzero,hwb,hweight,div_nonneg (show 0≤(min (A^2) ((8/3)*A+5/3)*(744132/1000000000)+2*A*(1/1000000)) by positivity) (by norm_num : (0:ℝ)≤314159/100000)]
      have hpi := div_le_div_of_nonneg_left hpos Real.pi_pos (by linarith only [Real.pi_lt_d4] : Real.pi≤31416/10000)
      have hcost : (min (A^2) ((8/3)*A+5/3)*twinDiscrepancy x y+2*A*cutoffFraction x y (regularQ y))/Real.pi ≤ (min (A^2) ((8/3)*A+5/3)*(744132/1000000000)+2*A*(1/1000000))/(314159/100000) := by
        apply div_le_div₀ (by positivity) (add_le_add (mul_le_mul_of_nonneg_left hd (le_min (sq_nonneg A) (by positivity)))
          (mul_le_mul_of_nonneg_left hk (by positivity))) (by norm_num)
        linarith only [Real.pi_gt_d20]
      have hmodel : linearWeight regularTheta v+finiteGain (i+2) ≤
          (Certificate102.peakPrimitive 24 A-(min (A^2) ((8/3)*A+5/3)*twinDiscrepancy x y+2*A*cutoffFraction x y (regularQ y)))/Real.pi := by
        rw [sub_div]
        linarith only [hg,hweight,hpi,hcost]
      by_cases hneg : linearWeight regularTheta v+finiteGain (i+2)≤0
      · exact (mul_nonpos_of_nonneg_of_nonpos hscale hneg).trans (integral_nonneg fun _ => sq_nonneg _)
      · apply le_trans (mul_le_mul_of_nonneg_left hmodel hscale)
        apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ hT hz 2) hY.le)
          ((le_of_not_ge hneg).trans hmodel))
        convert hpeak using 1 <;> dsimp [Z,Y,A] <;> ring
  · have hzero : (∑ i ∈ Finset.range 511, finiteGain (i+2)*Certificate99.binWeight Q i q) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Certificate99.binWeight_as_indicator hQ,if_neg (fun h => existsBin ⟨i,hi,h⟩),mul_zero]
    simpa only [hzero,add_zero] using hb

end TwinBrunSieve.Certificate107
