import TwinJacobsthal.Pass160EarlyCredit
import TwinJacobsthal.Pass153HighSeed

namespace TwinJacobsthal.Pass161
open Goldbach.ArithmeticSupports Pass103 Pass107 Pass124 Pass128 Pass129
open Pass136 Pass137 Pass139 Pass141 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

/-- Retain the certified arithmetic floor when comparing the actual
Selberg seed with a selected numerical ceiling. -/
theorem first_seed_ceiling {z : ℝ} (hz : Real.exp 6000 ≤ z) {j : ℕ}
    (hj : 2049 ≤ j) (ht : j ≤ 4096) {bound : ℕ}
    (hb : (D:ℚ) ≤ (bound:ℚ)*shortFirstFloorQ j) :
    scaledMain D z (strictSeed z (earlyShortLevel z j)).upper.weights ≤ bound := by
  let q := ⌈z⌉₊
  let u := (shortExpQ j:ℝ)
  let level := earlyShortLevel z j
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz0 : 0 ≤ z := by linarith
  have hq := hz.trans (Nat.le_ceil z)
  have hx : 1 ≤ u ∧ u ≤ 2 := short_first_exponent_bounds hj ht
  have hm := ceiling_micro_slack_cubic hz (show 0 ≤ u by linarith only [hx.1])
    (show u ≤ 3 by linarith only [hx.2])
  have hs : z^(u+1/10^6) ≤ Real.sqrt level := by
    apply (Real.le_sqrt (Real.rpow_nonneg hz0 _) (Real.rpow_nonneg hz0 _)).mpr
    rw [← Real.rpow_natCast,← Real.rpow_mul hz0]
    have he : (u+1/10^6)*(2:ℕ)=(j:ℝ)/1024-98/10^6 := by unfold u shortExpQ; push_cast; ring
    rw [he]
  have hX : 1 < Real.sqrt level := (Real.one_lt_rpow hz1 (by linarith only [hx.1])).trans_le hs
  have hf : 0 < (shortFirstFloorQ j:ℝ) := by exact_mod_cast (short_first_row_data hj ht).2.1
  have hfloor : (shortFirstFloorQ j:ℝ) ≤ arithmetic q u :=
    short_first_arithmetic_floor hq hj ht
  have hA : 0 < arithmetic q u := hf.trans_le hfloor
  have h := strict_seed_normalized_le hX (hm.trans_le hs) hA
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  have heq : (strictSeed z level).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt level) := by
    unfold strictSeed
    simp only [Pass124.reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hX]
  have hB : (D:ℝ)*(1/arithmetic q u) ≤ (bound:ℝ) := by
    rw [← div_eq_mul_one_div]
    apply (div_le_iff₀ hA).mpr
    have hbR : (D:ℝ) ≤ (bound:ℝ)*(shortFirstFloorQ j:ℝ) := by exact_mod_cast hb
    exact hbR.trans (mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg bound))
  change scaledMain D z (strictSeed z level).upper.weights ≤ bound
  unfold scaledMain
  rw [strictSeed_upper_exact,heq]
  push_cast
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)).trans hB


/-- Exact upward rounding of the finite Selberg seed on the earlier mesh. -/
def seedFloor (j : ℕ) : ℚ :=
  if j ≤ 4096 then shortFirstFloorQ j else shortTriangleFloorQ j

def earlySeedExcess (j : ℕ) : ℕ := ⌈(D:ℚ)/seedFloor j⌉₊-D

private theorem floor_pos {j : ℕ} (hj : 2049 ≤ j) (ht : j ≤ 5489) : 0 < seedFloor j := by
  unfold seedFloor
  split
  · exact (short_first_row_data hj (by assumption)).2.1
  · exact (short_triangle_row_data (by omega : 4097 ≤ j) ht).2.1

theorem early_seed_excess_bound {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {j : ℕ}
    (hj : 2049 ≤ j) (ht : j ≤ 5489) :
    scaledMain D z (strictSeed z (earlyShortLevel z j)).upper.weights-(D:ℝ) ≤ earlySeedExcess j := by
  let cap := ⌈(D:ℚ)/seedFloor j⌉₊
  have hcap : (D:ℚ) ≤ (cap:ℚ)*seedFloor j :=
    (div_le_iff₀ (floor_pos hj ht)).mp (Nat.le_ceil _)
  have hB : scaledMain D z (strictSeed z (earlyShortLevel z j)).upper.weights ≤ cap := by
    by_cases h : j ≤ 4096
    · have hz6 : Real.exp 6000 ≤ z :=
        (Real.exp_le_exp.mpr (by norm_num : (6000:ℝ) ≤ 600000)).trans (by linarith)
      exact first_seed_ceiling hz6 hj h (by simpa only [seedFloor,if_pos h] using hcap)
    · exact Pass160.triangle_seed_ceiling hz (by omega) ht (by simpa only [seedFloor,if_neg h] using hcap)
  exact (sub_le_sub_right hB _).trans (Pass128.real_sub_le_nat_sub cap D)

private theorem slope_decay_sq {z : ℝ} (hz : 1 < z) (hlog : 2500000 ≤ Real.log z) :
    Real.exp (-(Real.log z*(98/10^6))) ≤ (sieveV z)^2/10^76 := by
  let u := Real.log z*(98/10^6)
  have hu : (245:ℝ) ≤ u := by dsimp [u]; linarith
  have hu₀ : 0 < u := by linarith
  have hz₀ : 0 < z := by linarith
  have hz19 : (19:ℝ) ≤ z := by
    have hex : Real.exp 6000 ≤ z := (Real.le_log_iff_exp_le hz₀).mp (by linarith)
    linarith [Real.add_one_le_exp (6000:ℝ)]
  have hV₁ : 2 ≤ sieveV z*(Real.log z)^2 := by
    linarith only [(Pass100.lower_both_global hz19).1]
  have hV₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hV₁ 2
  have hV : 4 ≤ (sieveV z)^2*(Real.log z)^4 := by nlinarith only [hV₂]
  have hs := Real.pow_div_factorial_le_exp u hu₀.le 192
  have hpoly : (10^6/98:ℝ)^4*(Nat.factorial 192:ℕ) ≤ (4/10^76)*u^188 :=
    (by norm_num [Nat.factorial] : (10^6/98:ℝ)^4*(Nat.factorial 192:ℕ) ≤ (4/10^76)*245^188).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu 188) (by norm_num))
  have hx : (Real.log z)^4 ≤ (4/10^76)*Real.exp u := by
    have he : Real.log z=10^6/98*u := by unfold u; ring
    calc
      _ = ((10^6/98)*u)^4 := congrArg (fun v : ℝ => v^4) he
      _ ≤ ((4/10^76)*u^192)/(Nat.factorial 192:ℕ) := by
        apply (le_div_iff₀ (by positivity : (0:ℝ)<(Nat.factorial 192:ℕ))).mpr
        calc
          _ = ((10^6/98:ℝ)^4*(Nat.factorial 192:ℕ))*u^4 := by ring
          _ ≤ ((4/10^76)*u^188)*u^4 := mul_le_mul_of_nonneg_right hpoly (by positivity)
          _ = _ := by ring
      _ = (4/10^76)*(u^192/(Nat.factorial 192:ℕ)) := mul_div_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  have hdecay : (Real.log z)^4*Real.exp (-u) ≤ 4/10^76 := by
    rw [Real.exp_neg,←div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos u)).mpr hx
  change Real.exp (-u) ≤ (sieveV z)^2/10^76
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Real.log z)^4)
  nlinarith only [hV,hdecay]

theorem early_seed_full_norm_high {z : ℝ} (hz : 1 < z) (hlog : 2500000 ≤ Real.log z)
    {j : ℕ} (hj : 2049 ≤ j) :
    fullNorm z (strictSeed z (earlyShortLevel z j)).upper.weights ≤
      z^((j:ℝ)/1024)*sieveV z/10^76 := by
  have hj' : (2049:ℝ) ≤ j := by exact_mod_cast hj
  have ht : 1 ≤ earlyShortLevel z j := Real.one_le_rpow hz.le (by linarith)
  calc
    _ ≤ ((strictSeed z (earlyShortLevel z j)).upper.budget:ℝ) :=
      Rat.cast_le.mpr (strictSeed z (earlyShortLevel z j)).upper.remainder_le
    _ ≤ earlyShortLevel z j/sieveV z := by
      simpa only [max_eq_right ht] using strictSeed_full_budget_le z (earlyShortLevel z j)
    _ ≤ _ := by
      unfold earlyShortLevel
      rw [sub_eq_add_neg,Real.rpow_add (by linarith : 0 < z), Real.rpow_def_of_pos
        (by linarith : 0 < z) (-(98/10^6):ℝ),mul_div_assoc,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_iff₀ (sieveV_pos _)).mpr
      convert slope_decay_sq hz hlog using 1
      · congr 1
        ring
      · ring


/-- The seed chosen at a fine grid index, with the analytic excess and full
norm that the two-tick sweep will use at its leaves. -/
def fineSeedLevel (z : ℝ) (j : ℕ) : ℝ :=
  if j ≤ 5489 then earlyShortLevel z j else Pass146.shortLevel z (j/32)

def fineSeedExcess (j : ℕ) : ℕ :=
  if j ≤ 5489 then earlySeedExcess j else Pass153.highSeedCost (j/32)

theorem fine_seed_certificate {z : ℝ} (hz : Real.exp 600000+1 ≤ z)
    (hlog : 2500000 ≤ Real.log z) {j : ℕ} (hj : 2049 ≤ j) (ht : j < 31232) :
    let w := (strictSeed z (fineSeedLevel z j)).upper.weights
    scaledMain D z w-(D:ℝ) ≤ fineSeedExcess j ∧
      SieveUpper (strictSievePrimes z) w ∧ fullNorm z w ≤ z^((j:ℝ)/1024)*sieveV z/10^76 := by
  have hz1 : 1 < z := by linarith [Real.exp_pos (600000:ℝ)]
  by_cases h : j ≤ 5489
  · simp only [fineSeedLevel,fineSeedExcess,if_pos h]
    exact ⟨early_seed_excess_bound hz hj h, (strictSeed z _).upper.certificate.upper,
      early_seed_full_norm_high hz1 hlog hj⟩
  · simp only [fineSeedLevel,fineSeedExcess,if_neg h]
    have hb : 65 ≤ j/32 := by omega
    have ht' : j/32 ≤ 975 := by omega
    refine ⟨?_, (strictSeed z _).upper.certificate.upper, ?_⟩
    · have hm := Pass153.high_seed_main hz hb ht'
      linarith only [hm]
    · have hnorm := Pass146.seed_norm_le hz1 (by linarith : (30000:ℝ) ≤ Real.log z)
        (show 32 ≤ j/32 by omega)
      have hgrid : (32:ℝ)*(↑(j/32):ℝ) ≤ (j:ℝ) := by
        exact_mod_cast (show 32*(j/32) ≤ j by omega)
      have hr := Real.rpow_le_rpow_of_exponent_le hz1.le
        (show (↑(j/32):ℝ)/32 ≤ (j:ℝ)/1024 by linarith only [hgrid])
      exact hnorm.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hr (sieveV_pos z).le) (by norm_num))

end
end TwinJacobsthal.Pass161
