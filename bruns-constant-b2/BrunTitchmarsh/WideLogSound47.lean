import BrunTitchmarsh.WideLogEval47
import JacobsthalFormal.FastSharpLogV226

namespace BrunTitchmarsh
open JacobsthalFormal JacobsthalLean
set_option maxHeartbeats 0
theorem wideLogPosNat47_sound {n : ℕ} {out : NIV}
    (he : wideLogPosNat47 n = some out) : Encloses out (Real.log (n : ℝ)) := by
  unfold wideLogPosNat47 at he
  dsimp only at he
  let e := findLog2Shift n 64 0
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

end BrunTitchmarsh
