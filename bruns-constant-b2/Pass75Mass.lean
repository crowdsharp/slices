import Pass75Head
import Pass75TailGroup00
import Pass75Range06
import Pass75Range07
import Pass75Range08
import Pass75Range09
import Pass75Segment10
import Pass75Segment11
import Pass75TailGroup02
import Pass75TailGroup03
import Pass75TailGroup04
import Pass75TailGroup05

namespace TwinBrunSieve.Certificate75
private theorem terminal : h6TerminalBound 6 2252369866831054265 ≤ (6406094219/1000000000000 : ℝ) := by
  have h := h6TerminalBound_rational_upper (n:=2252369866831054265) (r:=2341520401/500000)
    (by norm_num) (by norm_num) (by norm_num)
  have hu : rationalH6TerminalUpper (2341520401/500000) ≤ (6406094219/1000000000000 : ℚ) := by
    norm_num [rationalH6TerminalUpper]
  have huR : (rationalH6TerminalUpper (2341520401/500000) : ℝ) ≤
      ((6406094219/1000000000000 : ℚ) : ℝ) := Rat.cast_le.mpr hu
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at huR
  exact h.trans huR

theorem prime_tail_upper : h6PrimeTail 1019 ≤ (4643:ℝ)/10^4 := by
  have ht := (h6PrimeExcess_tail_bound (N:=2252369866831054265) (by norm_num)).trans terminal
  change h6PrimeTail 2252369866831054265 ≤ _ at ht
  linarith only [ht,tail_block_00,tail_block_01,tail_block_02,tail_block_03,tail_block_04,tail_block_05,tail_block_06,tail_block_07,tail_block_08,tail_block_09,tail_block_10,tail_block_11,tail_block_12,tail_block_13,tail_block_14,tail_block_15,tail_block_16,tail_block_17,tail_block_18,tail_block_19,tail_block_20,tail_block_21,tail_block_22,tail_block_23,tail_block_24,tail_block_25,tail_block_26,tail_block_27,tail_block_28,tail_block_29,tail_block_30,tail_block_31,tail_block_32]

theorem absolute_mass_upper : kernelAbsoluteMass (2/5) ≤ (3374:ℝ)/10 := by
  have h := rational_log_certificate (x:=15915/10000) (q:=15915/20000)
    (lo:=4643/10000) (hi:=1/2) 1 12
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  norm_num at h
  have he : Real.exp (h6PrimeTail 1019) ≤ (15915:ℝ)/10000 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).mp
    exact prime_tail_upper.trans (by linarith only [h.1])
  exact (kernelAbsoluteMass_two_fifths_le_head_exp_primeTail 1019).trans
    ((mul_le_mul h6PartialProduct_1019_certificate he (Real.exp_pos _).le (by norm_num)).trans
      (by norm_num))
end TwinBrunSieve.Certificate75
