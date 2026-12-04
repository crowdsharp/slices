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
  have hlo := sum_le_tsum (Finset.range 20) (fun i _ => hnonneg i) hs.summable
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
    simp only [Option.bind_eq_bind, Option.bind_eq_some'] at he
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
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at hc
  obtain ⟨r, hr, hl⟩ := hc
  simpa only [Nat.cast_ofNat] using encloses_logSmallRatio (encloses_frac hr) hl

theorem sharpLogThirtyTwoTwentyFifths_sound :
    Encloses sharpLogThirtyTwoTwentyFifths (Real.log (32 / 25 : ℝ)) := by
  have hc := sharpLogThirtyTwoTwentyFifths_checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at hc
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
    · simp only [Option.bind_eq_bind, Option.bind_eq_some'] at he
      obtain ⟨r, hr, lr, hlr, ho⟩ := he
      cases Option.some.inj ho
      have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
      have htot := encloses_add hbase hlr'
      have hid : (e : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (p2 : ℝ)) = Real.log (n : ℝ) := by
        rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (div_pos hn_pos hp2R_pos).ne',
          mul_div_cancel₀ _ hp2R_pos.ne']
      rwa [hid] at htot
    · split at he
      · simp only [Option.bind_eq_bind, Option.bind_eq_some'] at he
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
          field_simp [hp2R_pos.ne']
          ring
        rw [hp2_cast] at hid
        rwa [hid] at htot
      · simp only [Option.bind_eq_bind, Option.bind_eq_some'] at he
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
          field_simp [hp2R_pos.ne']
          ring
        rw [hp2_cast] at hid
        rwa [hid] at htot

end

noncomputable section

end

end JacobsthalFormal
