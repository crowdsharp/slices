import JacobsthalFormal.MertensWeightedConstantBoundsV225
import JacobsthalFormal.FastSharpLogCertificatesV226

/-! Square-root-free 17-digit `NatInterval` logarithm evaluation via binary shift
plus three-way `[1, 32/25]` `artanh` decomposition (`2 = (5/4)^2 * (32/25)`),
together with 4-block certified evaluation of the weighted Mertens prime series
through `p ≤ 2047` and odd-prime step telescoping above `2047`. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000
namespace JacobsthalFormal
open JacobsthalLean Filter Set
open scoped BigOperators Topology

noncomputable section

theorem oddLogSum_bounds_eighth {w : ℝ} (hw : 0 ≤ w) (hw8 : w ≤ 1/8) :
    2 * oddLogSum w 10 ≤ Real.log (1 + w) - Real.log (1 - w) ∧
      Real.log (1 + w) - Real.log (1 - w) ≤ 2 * oddLogSum w 10 + 1 / (ivScale : ℝ) := by
  have hw1 : |w| < 1 := by rw [abs_of_nonneg hw]; linarith
  have hn1 : |-w| < 1 := by simpa using hw1
  have hspos := Real.hasSum_pow_div_log_of_abs_lt_one hw1
  have hsneg := Real.hasSum_pow_div_log_of_abs_lt_one hn1
  have hs : HasSum (fun i : ℕ => w^(i + 1) / (i + 1) - (-w)^(i + 1) / (i + 1))
      (Real.log (1 + w) - Real.log (1 - w)) := by
    convert hspos.sub hsneg using 1 <;> simp <;> ring
  have hnonneg (i : ℕ) : 0 ≤ w^(i + 1) / (i + 1) - (-w)^(i + 1) / (i + 1) := by
    have hp : (-w)^(i + 1) ≤ w^(i + 1) := by
      calc
        (-w)^(i + 1) ≤ |(-w)^(i + 1)| := le_abs_self _
        _ = w^(i + 1) := by simp [abs_of_nonneg hw]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hp (by positivity))
  have hlo := hs.summable.sum_le_tsum (Finset.range 20) (fun i _ => hnonneg i)
  rw [hs.tsum_eq, Finset.sum_sub_distrib, log_polynomial_difference] at hlo
  refine ⟨hlo, ?_⟩
  have hp := Real.abs_log_sub_add_sum_range_le hw1 20
  have hn := Real.abs_log_sub_add_sum_range_le hn1 20
  simp only [abs_of_nonneg hw, abs_neg, sub_neg_eq_add] at hp hn
  have he := log_polynomial_difference w
  have hr : 2 * w^21 / (1 - w) ≤ 1 / (ivScale : ℝ) := by
    calc
      2 * w^21 / (1 - w) ≤ 2 * (1/8 : ℝ)^21 / (1 - 1/8) := by gcongr
      _ ≤ 1 / (ivScale : ℝ) := by norm_num [ivScale]
  have hp' := (abs_le.mp hp).1
  have hn' := (abs_le.mp hn).2
  have hr' : 2 * (w^21 / (1 - w)) ≤ 1 / (ivScale : ℝ) := by simpa only [mul_div_assoc] using hr
  norm_num only at hp' hn'
  linarith only [he, hp', hn', hr']

end


noncomputable section

theorem encloses_logSmallRatio {a out : NIV} {y : ℝ} (ha : Encloses a y)
    (he : logSmallRatio a = some out) : Encloses out (Real.log y) := by
  unfold logSmallRatio at he
  split at he
  next => contradiction
  next h =>
    have hlo : ivScale ≤ a.lo := by omega
    have hhi : 25 * a.hi ≤ 32 * ivScale := by omega
    have hy : 1 ≤ y ∧ 25 * y ≤ 32 := by
      have hl : (ivScale : ℝ) ≤ a.lo := by exact_mod_cast hlo
      have hh : 25 * (a.hi : ℝ) ≤ 32 * (ivScale : ℝ) := by exact_mod_cast hhi
      have hS := scale_pos
      constructor <;> nlinarith [ha.1, ha.2]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨num, hn, w, hw, ser, hs, ho⟩ := he
    cases Option.some.inj ho
    have hn' := encloses_sub ha (show Encloses (NIV.ofNat 1) (1 : ℝ) by simpa using encloses_ofNat 1) hn
    have hd' := encloses_add ha (show Encloses (NIV.ofNat 1) (1 : ℝ) by simpa using encloses_ofNat 1)
    have hw' := encloses_div hn' hd' hw
    have hp : Encloses w (((y - 1) / (y + 1))^(2 * 0 + 1)) := by simpa using hw'
    have hz : Encloses w (oddLogSum ((y - 1) / (y + 1)) (0 + 1)) := by simpa [oddLogSum] using hw'
    have hser := encloses_artanhLoop (encloses_mul hw' hw') hp hz 9 hs
    have hw8 : (y - 1) / (y + 1) ≤ 1 / 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hb := oddLogSum_bounds_eighth hw'.nonneg hw8
    rw [log_from_ratio hy.1] at hb
    have hS := scale_pos
    have hpad : (1 / (ivScale : ℝ)) * (ivScale : ℝ) = 1 := by field_simp [hS.ne']
    dsimp [Encloses] at hser ⊢
    push_cast
    constructor <;> nlinarith [hser.1, hser.2, hb.1, hb.2, hpad]

end


noncomputable section

theorem sharpLogFiveFourths_sound : Encloses sharpLogFiveFourths (Real.log (5 / 4 : ℝ)) := by
  have hc := sharpLogFiveFourths_checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨r, hr, hl⟩ := hc
  simpa only [Nat.cast_ofNat] using encloses_logSmallRatio (encloses_frac hr) hl

theorem sharpLogThirtyTwoTwentyFifths_sound :
    Encloses sharpLogThirtyTwoTwentyFifths (Real.log (32 / 25 : ℝ)) := by
  have hc := sharpLogThirtyTwoTwentyFifths_checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨r, hr, hl⟩ := hc
  simpa only [Nat.cast_ofNat] using encloses_logSmallRatio (encloses_frac hr) hl

theorem sharpLogEightFifths_sound : Encloses sharpLogEightFifths (Real.log (8 / 5 : ℝ)) := by
  have h := encloses_add sharpLogFiveFourths_sound sharpLogThirtyTwoTwentyFifths_sound
  have hl : Real.log (5 / 4 : ℝ) + Real.log (32 / 25 : ℝ) = Real.log (8 / 5 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rwa [hl] at h

theorem sharpLogTwo_sound : Encloses sharpLogTwo (Real.log 2) := by
  have h := encloses_add sharpLogEightFifths_sound sharpLogFiveFourths_sound
  have hl : Real.log (8 / 5 : ℝ) + Real.log (5 / 4 : ℝ) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rwa [hl] at h

theorem sharpLogTenNinths_sound : Encloses sharpLogTenNinths (Real.log (10 / 9 : ℝ)) := by
  have hc := sharpLogTenNinths_checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨r, hr, hl⟩ := hc
  simpa only [Nat.cast_ofNat] using encloses_logSmallRatio (encloses_frac hr) hl

theorem sharpLogSixFifths_sound : Encloses sharpLogSixFifths (Real.log (6 / 5 : ℝ)) := by
  have hc := sharpLogSixFifths_checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨r, hr, hl⟩ := hc
  simpa only [Nat.cast_ofNat] using encloses_logSmallRatio (encloses_frac hr) hl

end


noncomputable section

theorem encloses_sharpLogPosNat {n : ℕ} {out : NIV}
    (he : sharpLogPosNat n = some out) : Encloses out (Real.log (n : ℝ)) := by
  unfold sharpLogPosNat at he
  dsimp only at he
  let e := findLog2Shift n 24 0
  let p2 := 2 ^ e
  change (if n < p2 ∨ 2 * p2 < n then none else _) = some out at he
  split at he
  next => contradiction
  next hbd =>
    have hp2_pos : 0 < p2 := Nat.pos_of_ne_zero (by positivity)
    have hn_lo : p2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hp2_pos hn_lo)
    have hp2R_pos : (0 : ℝ) < p2 := by exact_mod_cast hp2_pos
    have hp2_cast : (p2 : ℝ) = (2 : ℝ) ^ e := by dsimp [p2]; push_cast; rfl
    have hbase : Encloses (NIV.mul (NIV.ofNat e) sharpLogTwo) ((e : ℝ) * Real.log 2) :=
      encloses_mul (encloses_ofNat e) sharpLogTwo_sound
    have hlog_p2 : Real.log (p2 : ℝ) = (e : ℝ) * Real.log 2 := by
      rw [hp2_cast, Real.log_pow]
    split at he
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨r, hr, lr, hlr, ho⟩ := he
      cases Option.some.inj ho
      have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
      have htot := encloses_add hbase hlr'
      have hid : (e : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (p2 : ℝ)) = Real.log (n : ℝ) := by
        rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (div_pos hn_pos hp2R_pos).ne',
          mul_div_cancel₀ _ hp2R_pos.ne']
      rwa [hid] at htot
    · split at he
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨r, hr, lr, hlr, ho⟩ := he
        cases Option.some.inj ho
        have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
        have htot := encloses_add (encloses_add hbase sharpLogFiveFourths_sound) hlr'
        push_cast at hlr' htot
        have hid : (e : ℝ) * Real.log 2 + Real.log (5 / 4 : ℝ) +
            Real.log (4 * (n : ℝ) / (5 * (p2 : ℝ))) = Real.log (n : ℝ) := by
          rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (by norm_num : (5 / 4 : ℝ) ≠ 0),
            ← Real.log_mul (mul_ne_zero hp2R_pos.ne' (by norm_num))
              (div_pos (by positivity) (by positivity)).ne']
          congr 1
          field_simp [hp2R_pos.ne'] <;> ring
        rw [hp2_cast] at hid
        rwa [hid] at htot
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨r, hr, lr, hlr, ho⟩ := he
        cases Option.some.inj ho
        have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
        have htot := encloses_add (encloses_add hbase sharpLogEightFifths_sound) hlr'
        push_cast at hlr' htot
        have hid : (e : ℝ) * Real.log 2 + Real.log (8 / 5 : ℝ) +
            Real.log (5 * (n : ℝ) / (8 * (p2 : ℝ))) = Real.log (n : ℝ) := by
          rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (by norm_num : (8 / 5 : ℝ) ≠ 0),
            ← Real.log_mul (mul_ne_zero hp2R_pos.ne' (by norm_num))
              (div_pos (by positivity) (by positivity)).ne']
          congr 1
          field_simp [hp2R_pos.ne'] <;> ring
        rw [hp2_cast] at hid
        rwa [hid] at htot

end


noncomputable section

theorem mertensWeightedTermEval_sound {p : ℕ} {v : NIV}
    (he : mertensWeightedTermEval p = some v) : Encloses v (mertensWeightedCorrection p) := by
  unfold mertensWeightedTermEval at he
  by_cases hp : p.Prime
  · rw [if_pos hp] at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨lp, hlp, hv⟩ := he
    have hd := encloses_div (encloses_sharpLogPosNat hlp) (encloses_ofNat (p * (p - 1))) hv
    have hcast : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    rw [hcast] at hd
    simpa [mertensWeightedCorrection, hp] using hd
  · rw [if_neg hp] at he
    cases Option.some.inj he
    simpa [mertensWeightedCorrection, hp] using encloses_ofNat 0

theorem mertensWeightedBlockEval_sound {start n : ℕ} {v : NIV}
    (he : mertensWeightedBlockEval start n = some v) :
    Encloses v (∑ k ∈ Finset.range n, mertensWeightedCorrection (start + k)) := by
  induction n generalizing v with
  | zero =>
    simp only [mertensWeightedBlockEval, Option.some.injEq] at he
    subst v
    simpa using encloses_ofNat 0
  | succ n ih =>
    simp only [mertensWeightedBlockEval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨a, ha, b, hb, hv⟩ := he
    cases Option.some.inj hv
    simpa only [Finset.sum_range_succ] using
      encloses_add (ih ha) (mertensWeightedTermEval_sound hb)

theorem mertensWeightedPrefix_extend {start n : ℕ} {v w : NIV}
    (h : Encloses v (∑ p ∈ Finset.range start, mertensWeightedCorrection p))
    (he : mertensWeightedBlockEval start n = some w) :
    Encloses (NIV.add v w) (∑ p ∈ Finset.range (start + n), mertensWeightedCorrection p) := by
  rw [Finset.sum_range_add]
  exact encloses_add h (mertensWeightedBlockEval_sound he)

theorem mwPrefix2048_sound :
    Encloses mwPrefix2048 (∑ p ∈ Finset.range 2048, mertensWeightedCorrection p) := by
  have h0 : Encloses mwBlock0 (∑ p ∈ Finset.range 512, mertensWeightedCorrection p) := by
    simpa only [Nat.zero_add] using mertensWeightedBlockEval_sound mwBlock0_checked
  have h1 := mertensWeightedPrefix_extend h0 mwBlock1_checked
  norm_num only [show 512 + 512 = 1024 from rfl] at h1
  have h2 := mertensWeightedPrefix_extend h1 mwBlock2_checked
  norm_num only [show 1024 + 512 = 1536 from rfl] at h2
  have h3 := mertensWeightedPrefix_extend h2 mwBlock3_checked
  norm_num only [show 1536 + 512 = 2048 from rfl] at h3
  exact h3

private def oddPrimeTailStep2047 (m : ℕ) : ℝ :=
  if m % 2 = 1 then (Real.log (m : ℝ) + 2049 / 2047) / (2 * (m : ℝ))
  else (Real.log ((m - 1 : ℕ) : ℝ) + 2049 / 2047) / (2 * ((m - 1 : ℕ) : ℝ))

private theorem oddPrimeTailStep2047_nonneg {m : ℕ} (hm : 2047 ≤ m) :
    0 ≤ oddPrimeTailStep2047 m := by
  unfold oddPrimeTailStep2047
  split_ifs with hodd
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact div_nonneg (add_nonneg (Real.log_nonneg hm1) (by norm_num)) (by positivity)
  · have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
    exact div_nonneg (add_nonneg (Real.log_nonneg hm1) (by norm_num)) (by positivity)

private theorem mertensWeightedCorrection_le_oddStep2047 {m : ℕ} (hm : 2047 ≤ m) :
    mertensWeightedCorrection (m + 1) ≤
      oddPrimeTailStep2047 m - oddPrimeTailStep2047 (m + 1) := by
  by_cases hodd : m % 2 = 1
  · have heven : (m + 1) % 2 ≠ 1 := by omega
    have hnotp : ¬ (m + 1).Prime := by
      intro hp
      rcases hp.eq_two_or_odd with h2 | ho <;> omega
    have hcorr0 : mertensWeightedCorrection (m + 1) = 0 := by
      simp [mertensWeightedCorrection, hnotp]
    have hstep_eq : oddPrimeTailStep2047 (m + 1) = oddPrimeTailStep2047 m := by
      simp [oddPrimeTailStep2047, hodd, heven]
    rw [hcorr0, hstep_eq, sub_self]
  · have hm1_odd : (m + 1) % 2 = 1 := by omega
    let a : ℝ := ((m - 1 : ℕ) : ℝ)
    have ha2047 : (2047 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast (show 2047 ≤ m - 1 by omega)
    have ha0 : 0 < a := by linarith
    have hm1_cast : ((m + 1 : ℕ) : ℝ) = a + 2 := by
      dsimp [a]; rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast<;> ring
    have hcorr_le : mertensWeightedCorrection (m + 1) ≤ Real.log (a + 2) / ((a + 2) * (a + 1)) := by
      unfold mertensWeightedCorrection
      split_ifs with hp
      · rw [hm1_cast, show a + 2 - 1 = a + 1 by ring]
      · exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    have hden_le : Real.log (a + 2) / ((a + 2) * (a + 1)) ≤ Real.log (a + 2) / ((a + 2) * a) :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) (by nlinarith)
    have hlog_diff : (a + 2) * (Real.log (a + 2) - Real.log a) ≤ 4098 / 2047 := by
      have hl := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < a + 2) ha0)
      rw [Real.log_div (by linarith) ha0.ne', show (a + 2) / a - 1 = 2 / a by field_simp<;> ring] at hl
      have hm_l := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ a + 2)
      have h4a : 4 / a ≤ 4 / 2047 := div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 2047) ha2047
      have hexp : (a + 2) * (2 / a) = 2 + 4 / a := by field_simp [ha0.ne']<;> ring
      linarith
    have htel : Real.log (a + 2) / ((a + 2) * a) ≤
        (Real.log a + 2049 / 2047) / (2 * a) -
          (Real.log (a + 2) + 2049 / 2047) / (2 * (a + 2)) := by
      have hden_pos : 0 < 2 * a * (a + 2) := by positivity
      rw [show (Real.log a + 2049 / 2047) / (2 * a) -
            (Real.log (a + 2) + 2049 / 2047) / (2 * (a + 2)) =
          ((a + 2) * Real.log a - a * Real.log (a + 2) + 4098 / 2047) /
            (2 * a * (a + 2)) by field_simp [ha0.ne', (show a + 2 ≠ 0 by linarith)]<;> ring,
        show Real.log (a + 2) / ((a + 2) * a) =
          (2 * Real.log (a + 2)) / (2 * a * (a + 2)) by
            field_simp [ha0.ne', (show a + 2 ≠ 0 by linarith)]<;> ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
    have hstep_diff : oddPrimeTailStep2047 m - oddPrimeTailStep2047 (m + 1) =
        (Real.log a + 2049 / 2047) / (2 * a) -
          (Real.log (a + 2) + 2049 / 2047) / (2 * (a + 2)) := by
      simp only [oddPrimeTailStep2047, if_neg hodd, if_pos hm1_odd, hm1_cast]
      rfl
    rw [hstep_diff]
    exact hcorr_le.trans (hden_le.trans htel)

private theorem oddPrimeTailStep2047_telescope (N : ℕ) :
    (∑ k ∈ Finset.range N, (oddPrimeTailStep2047 (k + 2047) - oddPrimeTailStep2047 (k + 2048))) =
      oddPrimeTailStep2047 2047 - oddPrimeTailStep2047 (N + 2047) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show N + 1 + 2047 = N + 2048 by omega]
    ring

theorem mertensWeightedCorrection_tail2047_upper :
    (∑' k : ℕ, mertensWeightedCorrection (k + 2048)) ≤ (2107 / 1000000 : ℝ) := by
  have hl2047 := (encloses_sharpLogPosNat sharpLog2047_checked).2
  norm_num [sharpLog2047, ivScale] at hl2047
  have h2047 : oddPrimeTailStep2047 2047 ≤ (2107 / 1000000 : ℝ) := by
    have hmod : (2047 : ℕ) % 2 = 1 := by norm_num
    norm_num only [oddPrimeTailStep2047, hmod, if_true, Nat.cast_ofNat]
    linarith only [hl2047]
  apply Real.tsum_le_of_sum_range_le (fun k => mertensWeightedCorrection_nonneg (k + 2048))
  intro N
  calc
    (∑ k ∈ Finset.range N, mertensWeightedCorrection (k + 2048)) ≤
        ∑ k ∈ Finset.range N,
          (oddPrimeTailStep2047 (k + 2047) - oddPrimeTailStep2047 (k + 2048)) := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [show k + 2047 + 1 = k + 2048 by omega] using
        mertensWeightedCorrection_le_oddStep2047 (by omega : 2047 ≤ k + 2047)
    _ = oddPrimeTailStep2047 2047 - oddPrimeTailStep2047 (N + 2047) :=
      oddPrimeTailStep2047_telescope N
    _ ≤ oddPrimeTailStep2047 2047 := by
      linarith [oddPrimeTailStep2047_nonneg (by omega : 2047 ≤ N + 2047)]
    _ ≤ (2107 / 1000000 : ℝ) := h2047

end

end JacobsthalFormal
