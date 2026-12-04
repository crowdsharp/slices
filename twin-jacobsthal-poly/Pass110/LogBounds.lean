import Pass106.BlockCore
import Mathlib.Data.Nat.Log

namespace Subcubic.Pass110
open Migration419.RationalLog

def exponent : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1,n => if 2^(k+1) ≤ n then k+1 else exponent k n

theorem exponent_bound (k n : ℕ) (h : 0 < n) : 2^(exponent k n) ≤ n := by
  induction k with
  | zero => simpa [exponent] using h
  | succ k ih => unfold exponent; split <;> assumption

def mantissa (n : ℕ) : ℚ := n / (2:ℚ)^(exponent 24 n)
def zeta (n : ℕ) : ℚ := 1-(mantissa n)⁻¹
def err (n : ℕ) : ℚ := |zeta n|^21/(1-|zeta n|) + 1/10^12
def upperLog (n : ℕ) : ℚ :=
  (exponent 24 n)*(69314718057/10^11) + (partialSum (zeta n) 20 + err n)
def lowerLog (n : ℕ) : ℚ :=
  (exponent 24 n)*(69314718055/10^11) + (partialSum (zeta n) 20 - err n)

theorem log_bounds (n : ℕ) (hn : 0 < n) :
    (lowerLog n : ℝ) ≤ Real.log n ∧ Real.log n ≤ (upperLog n : ℝ) := by
  have hpow : 2^(exponent 24 n) ≤ n := exponent_bound 24 n hn
  have hm : (1:ℚ) ≤ mantissa n := by
    apply (le_div_iff₀ (by positivity : (0:ℚ)<2^(exponent 24 n))).mpr
    rw [one_mul]; exact_mod_cast hpow
  have hmpos : 0 < mantissa n := by linarith
  have hz : |1-(mantissa n)⁻¹| < 1 := by
    rw [abs_lt]
    have hi := inv_pos.mpr hmpos
    have hj := (inv_le_one₀ hmpos).mpr hm
    constructor <;> linarith
  have h := bounds (mantissa n)
    (partialSum (zeta n) 20-err n) (partialSum (zeta n) 20+err n) 20 hz
    (by unfold err zeta; linarith) (by unfold err zeta; linarith)
  have hc : 0 < (mantissa n:ℝ) := by exact_mod_cast hmpos
  have heq : (n:ℝ) = 2^(exponent 24 n)*(mantissa n : ℝ) := by
    unfold mantissa; push_cast; field_simp
  have hlog : Real.log (n:ℝ) = ((exponent 24 n):ℝ)*Real.log 2+Real.log (mantissa n:ℝ) := by
    conv_lhs => rw [heq,Real.log_mul (by positivity) hc.ne',Real.log_pow]
  rw [hlog]
  obtain ⟨hl,hu⟩ := Oppermann.Window2.log_two_bounds
  constructor
  · unfold lowerLog; push_cast
    have h1 := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) (exponent 24 n))
    push_cast at h
    linarith only [h1,h.1]
  · unfold upperLog; push_cast
    have h1 := mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α:=ℝ) (exponent 24 n))
    push_cast at h
    linarith only [h1,h.2]

end Subcubic.Pass110
