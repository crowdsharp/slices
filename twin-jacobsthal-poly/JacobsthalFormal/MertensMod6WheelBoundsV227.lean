import JacobsthalFormal.ZetaStieltjesConstantsV226
import JacobsthalFormal.Mod6WheelCertificatesV227

/-! Mod-6 wheel prime-tail potential `Φ_6(x) = (log x + 4099/4093)/(3*x)`
(reducing the analytic prime-tail prefactor by `1.5x` from `1/2` to `1/3` via
`p > 3 -> p ≡ 1, 5 (mod 6)`), combined with two-block `N = 1024` (`1024^(3/2) = 32768`)
evaluations for Euler--Mascheroni `γ` (`0.577209 < γ < 0.577222`) and Stieltjes
`γ_1` (`-0.072842 < γ_1 < -0.072790`), and eight-block `p ≤ 4095` summation to
certify `-1.33311 < D = E_w < -1.33233` purely inside the `NatInterval` closure. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000
namespace JacobsthalFormal
open JacobsthalLean Set Filter
open scoped BigOperators Topology

noncomputable section

private theorem rpow_1024_three_halves : (1024 : ℝ) ^ (3 / 2 : ℝ) = 32768 := by
  have h32 : (1024 : ℝ) = (32 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h32, ← Real.rpow_natCast (32 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
  norm_num

private theorem stieltjesBlockEval_sound {start n : ℕ} {v : NIV}
    (he : stieltjesBlockEval start n = some v) :
    Encloses v (∑ k ∈ Finset.range n, Real.log (start + k + 1 : ℝ) / (start + k + 1 : ℝ)) := by
  induction n generalizing v with
  | zero =>
    simp only [stieltjesBlockEval, Option.some.injEq, Finset.range_zero, Finset.sum_empty] at he ⊢
    subst v
    simpa using encloses_ofNat 0
  | succ n ih =>
    simp only [stieltjesBlockEval, Option.bind_eq_bind, Option.bind_eq_some'] at he
    obtain ⟨a, ha, l, hl, term, ht, hv⟩ := he
    cases Option.some.inj hv
    have ht' := encloses_div (encloses_sharpLogPosNat hl) (encloses_ofNat (start + n + 1)) ht
    push_cast at ht'
    rw [Finset.sum_range_succ]
    exact encloses_add (ih ha) ht'

/-- 5-decimal bounds on Euler--Mascheroni `γ` from `G_1024'(1)`. -/
theorem eulerMascheroni_mod6_bounds :
    (577209 / 1000000 : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < (577222 / 1000000 : ℝ) := by
  have hc := gammaMid1025_checked
  unfold gammaMid1025Eval at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at hc
  obtain ⟨h, hh, l, hl, s, hs, f, hf, ho⟩ := hc
  have hh' := encloses_harmonicAccEval
    (show Encloses (NIV.ofNat 0) (harmonic 0 : ℝ) by simpa using encloses_ofNat 0) hh
  simp only [Nat.zero_add] at hh'
  have hs' := encloses_sub hh' (encloses_sharpLogPosNat hl) hs
  have hmid := encloses_sub hs' (encloses_frac hf) ho
  have herr := abs_le.mp (eulerMascheroni_gammaMid_error (N := 1024) (by norm_num))
  simp only [Nat.cast_ofNat] at herr
  rw [rpow_1024_three_halves] at herr
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hmid herr
  have hlo := hmid.1
  have hhi := hmid.2
  change (577215585583673170 : ℝ) ≤
    ((harmonic 1025 : ℝ) - Real.log 1025 - 1 / 2050) * 1000000000000000000 at hlo
  change ((harmonic 1025 : ℝ) - Real.log 1025 - 1 / 2050) * 1000000000000000000 ≤
    (577215585583674817 : ℝ) at hhi
  have heq : eulerMidSeq 1025 = (harmonic 1025 : ℝ) - Real.log 1025 - 1 / 2050 := by
    simp only [eulerMidSeq, Nat.cast_ofNat, show (2 : ℝ) * 1025 = 2050 by norm_num]
  rw [← heq] at hlo hhi
  constructor <;> linarith only [hlo, hhi, herr.1, herr.2]

/-- 4-decimal certified enclosure `-0.072842 < γ_1 < -0.072790` for the first
Stieltjes constant from `G_1024''(1)`. -/
theorem stieltjesGamma1_sharp_bounds :
    -(72842 / 1000000 : ℝ) < stieltjesGamma1 ∧
      stieltjesGamma1 < -(72790 / 1000000 : ℝ) := by
  have hb0 : Encloses stieltjesBlk0_512Iv
      (∑ k ∈ Finset.range 512, Real.log (k + 1 : ℝ) / (k + 1 : ℝ)) := by
    simpa only [Nat.zero_add, Nat.cast_zero, zero_add] using stieltjesBlockEval_sound stieltjesBlk0_512_checked
  have hb1 := stieltjesBlockEval_sound stieltjesBlk1_513_checked
  have hp : Encloses (NIV.add stieltjesBlk0_512Iv stieltjesBlk1_513Iv)
      (∑ k ∈ Finset.range 1025, Real.log (k + 1 : ℝ) / (k + 1 : ℝ)) := by
    have hsplit : (1025 : ℕ) = 512 + 513 := rfl
    rw [hsplit, Finset.sum_range_add]
    convert encloses_add hb0 hb1 using 2
    apply Finset.sum_congr rfl
    intro k _; push_cast <;> ring
  have hs := stieltjesSub1025_checked
  unfold stieltjesSub1025Eval at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at hs
  obtain ⟨l, hl, sq, hsq, tr, htr, ho⟩ := hs
  have ho_eq : NIV.add sq tr = stieltjesSub1025Iv := Option.some.inj ho
  have hl' := encloses_sharpLogPosNat hl
  have hsq' := encloses_div (encloses_mul hl' hl') (encloses_ofNat 2) hsq
  have htr' := encloses_div hl' (encloses_ofNat 2050) htr
  have hsub := encloses_add hsq' htr'
  rw [ho_eq] at hsub
  norm_num only [Nat.cast_ofNat] at hp hsub
  have hp_lo := hp.1
  have hp_hi := hp.2
  have hs_lo := hsub.1
  have hs_hi := hsub.2
  change (23959982250549639154 : ℝ) ≤
    (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 at hp_lo
  change (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 ≤
    (23959982250549642414 : ℝ) at hp_hi
  change (24032798566582386060 : ℝ) ≤
    ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) * 1000000000000000000 at hs_lo
  change ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) * 1000000000000000000 ≤
    (24032798566582390576 : ℝ) at hs_hi
  have hmid_eq : stieltjesGamma1Mid 1025 =
      (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) -
        ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) := by
    unfold stieltjesGamma1Mid stieltjesGamma1Seq
    simp only [Nat.cast_ofNat, pow_two, show (2 : ℝ) * 1025 = 2050 by norm_num]
    ring
  have herr := abs_le.mp (stieltjesGamma1_mid_error (N := 1024) (by norm_num))
  simp only [Nat.cast_ofNat] at herr
  rw [rpow_1024_three_halves] at herr
  norm_num only [Nat.cast_ofNat] at herr
  constructor <;> linarith

theorem mwPrefix4096_sound :
    Encloses mwPrefix4096 (∑ p ∈ Finset.range 4096, mertensWeightedCorrection p) := by
  have h4 := mertensWeightedPrefix_extend mwPrefix2048_sound mwBlock4_checked
  norm_num only [show 2048 + 512 = 2560 from rfl] at h4
  have h5 := mertensWeightedPrefix_extend h4 mwBlock5_checked
  norm_num only [show 2560 + 512 = 3072 from rfl] at h5
  have h6 := mertensWeightedPrefix_extend h5 mwBlock6_checked
  norm_num only [show 3072 + 512 = 3584 from rfl] at h6
  have h7 := mertensWeightedPrefix_extend h6 mwBlock7_checked
  norm_num only [show 3584 + 512 = 4096 from rfl] at h7
  exact h7

private theorem not_prime_of_even_gt_two {m : ℕ} (hm : 2 < m) (he : m % 2 = 0) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_two_or_odd with h2 | ho <;> omega

private theorem not_prime_of_mod3_gt_three {m : ℕ} (hm : 3 < m) (h3 : m % 3 = 0) : ¬ m.Prime := by
  intro hp
  have hdvd3 : 3 ∣ m := Nat.dvd_of_mod_eq_zero h3
  have hnot_m3 : ¬ (m ∣ 3) := by
    intro hm3
    have hle := Nat.le_of_dvd (by omega : 0 < 3) hm3
    omega
  have hcop : m.Coprime 3 := hp.coprime_iff_not_dvd.mpr hnot_m3
  exact ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp hcop.symm) hdvd3

def mod6WheelPotential (x : ℝ) : ℝ :=
  (Real.log x + 4099 / 4093) / (3 * x)

private theorem mod6WheelPotential_nonneg {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ mod6WheelPotential x := by
  unfold mod6WheelPotential
  exact div_nonneg (add_nonneg (Real.log_nonneg hx) (by norm_num)) (by positivity)

private theorem mod6Wheel_block_bound (j : ℕ) :
    (∑ r ∈ Finset.range 6, mertensWeightedCorrection (4096 + 6 * j + r)) ≤
      mod6WheelPotential (4093 + 6 * (j : ℝ)) - mod6WheelPotential (4099 + 6 * (j : ℝ)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  have hr0 : mertensWeightedCorrection (4096 + 6 * j + 0) = 0 := by
    have hnp := not_prime_of_even_gt_two (m := 4096 + 6 * j + 0) (by omega) (by omega)
    simp only [mertensWeightedCorrection, if_neg hnp]
  have hr2 : mertensWeightedCorrection (4096 + 6 * j + 2) = 0 := by
    have hnp := not_prime_of_even_gt_two (m := 4096 + 6 * j + 2) (by omega) (by omega)
    simp only [mertensWeightedCorrection, if_neg hnp]
  have hr4 : mertensWeightedCorrection (4096 + 6 * j + 4) = 0 := by
    have hnp := not_prime_of_even_gt_two (m := 4096 + 6 * j + 4) (by omega) (by omega)
    simp only [mertensWeightedCorrection, if_neg hnp]
  have hr5 : mertensWeightedCorrection (4096 + 6 * j + 5) = 0 := by
    have hnp := not_prime_of_mod3_gt_three (m := 4096 + 6 * j + 5) (by omega) (by omega)
    simp only [mertensWeightedCorrection, if_neg hnp]
  rw [hr0, hr2, hr4, hr5]
  let x : ℝ := 4093 + 6 * (j : ℝ)
  have hx4093 : (4093 : ℝ) ≤ x := by dsimp [x]; linarith [(show (0 : ℝ) ≤ (j : ℝ) by positivity)]
  have hx0 : 0 < x := by linarith
  have hm1_cast : ((4096 + 6 * j + 1 : ℕ) : ℝ) = x + 4 := by dsimp [x]; push_cast <;> ring
  have hm3_cast : ((4096 + 6 * j + 3 : ℕ) : ℝ) = x + 6 := by dsimp [x]; push_cast <;> ring
  have hb1 : mertensWeightedCorrection (4096 + 6 * j + 1) ≤ Real.log (x + 6) / ((x + 6) * x) := by
    unfold mertensWeightedCorrection
    split_ifs with hp
    · rw [hm1_cast]
      have hlog : Real.log (x + 4) ≤ Real.log (x + 6) := Real.log_le_log (by linarith) (by linarith)
      have hden : (x + 6) * x ≤ (x + 4) * (x + 4 - 1) := by nlinarith
      exact (div_le_div_of_nonneg_right hlog (mul_nonneg (by linarith) (by linarith))).trans
        (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) hden)
    · exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hb3 : mertensWeightedCorrection (4096 + 6 * j + 3) ≤ Real.log (x + 6) / ((x + 6) * x) := by
    unfold mertensWeightedCorrection
    split_ifs with hp
    · rw [hm3_cast]
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) (by nlinarith)
    · exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hlog_diff : (x + 6) * (Real.log (x + 6) - Real.log x) ≤ 6 * (4099 / 4093 : ℝ) := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 6) hx0)
    rw [Real.log_div (by linarith) hx0.ne', show (x + 6) / x - 1 = 6 / x by field_simp <;> ring] at hl
    have hm_l := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ x + 6)
    have h36 : 36 / x ≤ 36 / 4093 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx4093
    have hexp : (x + 6) * (6 / x) = 6 + 36 / x := by field_simp [hx0.ne'] <;> ring
    linarith
  have htel : 2 * (Real.log (x + 6) / ((x + 6) * x)) ≤
      mod6WheelPotential x - mod6WheelPotential (x + 6) := by
    unfold mod6WheelPotential
    have hden_pos : 0 < 3 * x * (x + 6) := by positivity
    rw [show (Real.log x + 4099 / 4093) / (3 * x) -
          (Real.log (x + 6) + 4099 / 4093) / (3 * (x + 6)) =
        ((x + 6) * Real.log x - x * Real.log (x + 6) + 6 * (4099 / 4093)) /
          (3 * x * (x + 6)) by field_simp [hx0.ne', (show x + 6 ≠ 0 by linarith)] <;> ring,
      show 2 * (Real.log (x + 6) / ((x + 6) * x)) =
        (6 * Real.log (x + 6)) / (3 * x * (x + 6)) by
          field_simp [hx0.ne', (show x + 6 ≠ 0 by linarith)] <;> ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
  have hshift : 4099 + 6 * (j : ℝ) = x + 6 := by dsimp [x] <;> ring
  rw [hshift]
  linarith

private theorem sum_range_six_mul (f : ℕ → ℝ) (B : ℕ) :
    (∑ k ∈ Finset.range (6 * B), f k) =
      ∑ j ∈ Finset.range B, ∑ r ∈ Finset.range 6, f (6 * j + r) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show 6 * (B + 1) = 6 * B + 6 by ring, Finset.sum_range_add, ih]
    conv_rhs => rw [Finset.sum_range_succ]

private theorem mod6WheelPotential_telescope (B : ℕ) :
    (∑ j ∈ Finset.range B,
      (mod6WheelPotential (4093 + 6 * (j : ℝ)) - mod6WheelPotential (4099 + 6 * (j : ℝ)))) =
      mod6WheelPotential 4093 - mod6WheelPotential (4093 + 6 * (B : ℝ)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have he : (4093 : ℝ) + 6 * ((B : ℝ) + 1) = 4099 + 6 * (B : ℝ) := by ring
    rw [he]
    ring

/-- Mod-6 wheel bound on the prime tail above `4095`: `< 0.000759` (`1.5x` sharper
prefactor than mod-2 odd-integer telescoping). -/
theorem mertensWeightedCorrection_tail4095_mod6_upper :
    (∑' k : ℕ, mertensWeightedCorrection (k + 4096)) ≤ (759 / 1000000 : ℝ) := by
  have hl4093 := (encloses_sharpLogPosNat sharpLog4093_checked).2
  norm_num [sharpLog4093, ivScale] at hl4093
  have htop : mod6WheelPotential 4093 ≤ (759 / 1000000 : ℝ) := by
    unfold mod6WheelPotential
    linarith
  apply Real.tsum_le_of_sum_range_le (fun k => mertensWeightedCorrection_nonneg (k + 4096))
  intro N
  have hsub : Finset.range N ⊆ Finset.range (6 * N) := Finset.range_mono (by omega)
  calc
    (∑ k ∈ Finset.range N, mertensWeightedCorrection (k + 4096))
      ≤ ∑ k ∈ Finset.range (6 * N), mertensWeightedCorrection (k + 4096) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => mertensWeightedCorrection_nonneg (k + 4096))
    _ = ∑ j ∈ Finset.range N, ∑ r ∈ Finset.range 6,
          mertensWeightedCorrection (4096 + 6 * j + r) := by
        rw [sum_range_six_mul (fun k => mertensWeightedCorrection (k + 4096)) N]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro r _
        congr 1; omega
    _ ≤ ∑ j ∈ Finset.range N,
          (mod6WheelPotential (4093 + 6 * (j : ℝ)) - mod6WheelPotential (4099 + 6 * (j : ℝ))) :=
        Finset.sum_le_sum (fun j _ => mod6Wheel_block_bound j)
    _ = mod6WheelPotential 4093 - mod6WheelPotential (4093 + 6 * (N : ℝ)) :=
        mod6WheelPotential_telescope N
    _ ≤ mod6WheelPotential 4093 := by
        linarith [mod6WheelPotential_nonneg (show (1 : ℝ) ≤ 4093 + 6 * (N : ℝ) by linarith [(show (0 : ℝ) ≤ (N : ℝ) by positivity)])]
    _ ≤ (759 / 1000000 : ℝ) := htop

/-- Sharp mod-6 wheel certified enclosure `-1.33311 < D = E_w < -1.33233` (width `0.00078`). -/
theorem mertensWeightedConstant_mod6_bounds :
    -(133311 / 100000 : ℝ) < mertensWeightedConstant ∧
      mertensWeightedConstant < -(133233 / 100000 : ℝ) := by
  have hsplit := sum_add_tsum_nat_add 4096 mertensWeightedCorrection_summable
  have hpref := mwPrefix4096_sound
  have hp_lo := hpref.1
  have hp_hi := hpref.2
  norm_num [mwPrefix4096, mwPrefix2048, mwBlock0, mwBlock1, mwBlock2, mwBlock3,
    mwBlock4, mwBlock5, mwBlock6, mwBlock7, NIV.add, ivScale] at hp_lo hp_hi
  have htail_nn : 0 ≤ ∑' k : ℕ, mertensWeightedCorrection (k + 4096) :=
    tsum_nonneg (fun k => mertensWeightedCorrection_nonneg (k + 4096))
  have htail_hi := mertensWeightedCorrection_tail4095_mod6_upper
  have hγ := eulerMascheroni_mod6_bounds
  unfold mertensWeightedConstant
  rw [← hsplit]
  constructor <;> linarith

theorem mertensWeightedAnalyticConstant_mod6_bounds :
    -(133311 / 100000 : ℝ) < mertensWeightedAnalyticConstant ∧
      mertensWeightedAnalyticConstant < -(133233 / 100000 : ℝ) := by
  simpa only [mertensWeightedAnalyticConstant_eq_seriesConstant] using
    mertensWeightedConstant_mod6_bounds

end
end JacobsthalFormal
