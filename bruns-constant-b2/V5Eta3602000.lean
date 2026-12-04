import V5Weighted3602000

set_option autoImplicit false
namespace JacobsthalFormal.V5Transfer.Eta3602000
open JacobsthalFormal JacobsthalLean BrunTitchmarsh

private theorem log_bounds {p lo hi : ℕ}
    (h : (sharpLogPosNat p).any (fun v => decide (lo ≤ v.lo ∧ v.hi ≤ hi)) = true) :
    (lo:ℝ)/10^18 ≤ Real.log p ∧ Real.log p ≤ (hi:ℝ)/10^18 := by
  cases he : sharpLogPosNat p with
  | none => simp [he] at h
  | some v =>
    have hh : lo ≤ v.lo ∧ v.hi ≤ hi := by simpa [he] using h
    have a : (lo:ℝ) ≤ v.lo := by exact_mod_cast hh.1
    have b : (v.hi:ℝ) ≤ hi := by exact_mod_cast hh.2
    obtain ⟨hl,hu⟩ := encloses_sharpLogPosNat he
    change (v.lo:ℝ) ≤ Real.log (p:ℝ)*1000000000000000000 at hl
    change Real.log (p:ℝ)*1000000000000000000 ≤ (v.hi:ℝ) at hu
    constructor <;> linarith

private theorem shift_log_2 :
    (693147180559943309/10^18:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693147180559947309/10^18 :=
  log_bounds (p := 2) (lo := 693147180559943309) (hi := 693147180559947309) (by decide +kernel)

private theorem shift_log_3 :
    (1098612288668107691/10^18:ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1098612288668111691/10^18 :=
  log_bounds (p := 3) (lo := 1098612288668107691) (hi := 1098612288668111691) (by decide +kernel)

theorem primorial_shift_6 :
    (2045359906866/10^12:ℝ) < selbergEta 6 ∧ selbergEta 6 < 2045360171893/10^12 := by
  have h := selbergEta_one_3602000
  have e2 := selbergEta_mul_new_prime (M := 1) (p := 2) (by norm_num) (by decide) (by decide)
  norm_num at e2
  have e3 := selbergEta_mul_new_prime (M := 2) (p := 3) (by norm_num) (by decide) (by decide)
  norm_num at e3
  constructor <;> linarith [h.1, h.2, shift_log_2.1, shift_log_2.2, shift_log_3.1, shift_log_3.2]

end JacobsthalFormal.V5Transfer.Eta3602000
