import Pass75Mass

namespace TwinBrunSieve.Certificate90H6
open Certificate75
private theorem terminal : h6TerminalBound 6 2252369866831054265 ≤ (6406094219/1000000000000 : ℝ) := by
  have h := h6TerminalBound_rational_upper (n:=2252369866831054265) (r:=2341520401/500000)
    (by norm_num) (by norm_num) (by norm_num)
  have hu : rationalH6TerminalUpper (2341520401/500000) ≤ (6406094219/1000000000000 : ℚ) := by
    norm_num [rationalH6TerminalUpper]
  have huR : (rationalH6TerminalUpper (2341520401/500000) : ℝ) ≤
      ((6406094219/1000000000000 : ℚ) : ℝ) := Rat.cast_le.mpr hu
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at huR
  exact h.trans huR

theorem terminal_tail_bound : h6PrimeTail 326108 ≤ (157381:ℝ)/10^6 := by
  have ht := (h6PrimeExcess_tail_bound (N:=2252369866831054265) (by norm_num)).trans terminal
  change h6PrimeTail 2252369866831054265 ≤ _ at ht
  linarith only [ht,tail_block_12,tail_block_13,tail_block_14,tail_block_15,tail_block_16,tail_block_17,tail_block_18,tail_block_19,tail_block_20,tail_block_21,tail_block_22,tail_block_23,tail_block_24,tail_block_25,tail_block_26,tail_block_27,tail_block_28,tail_block_29,tail_block_30,tail_block_31,tail_block_32]

theorem exponential_tail_bound : Real.exp (h6PrimeTail 326108) ≤ (117046:ℝ)/100000 := by
  have h := rational_log_certificate (x:=117046/100000) (q:=117046/100000)
    (lo:=157381/10^6) (hi:=16/100) 0 20
    (by norm_num) (by norm_num [abs_div]) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h
  exact (Real.le_log_iff_exp_le (by norm_num)).mp (terminal_tail_bound.trans (by linarith only [h.1]))

theorem partial_le_full (n : ℕ) : h6PartialProduct n ≤ kernelAbsoluteMass (2/5) := by
  classical
  apply ge_of_tendsto h6LocalFactor_hasProd
  filter_upwards [Filter.eventually_ge_atTop (primeCutoff n)] with s hs
  change primeCutoff n ⊆ s at hs
  rw [← Finset.prod_sdiff hs]
  have hone : (1:ℝ) ≤ ∏ p ∈ s \ primeCutoff n, (1+h6LocalExcess p) := by
    calc
      1 = ∏ _p ∈ s \ primeCutoff n, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by linarith [h6LocalExcess_nonneg p])
  simpa only [one_mul,h6PartialProduct] using
    mul_le_mul_of_nonneg_right hone (h6PartialProduct_nonneg n)
end TwinBrunSieve.Certificate90H6
