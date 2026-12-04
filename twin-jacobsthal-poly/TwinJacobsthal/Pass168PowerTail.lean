import TwinJacobsthal.Pass105Powers
import TwinJacobsthal.RationalLogEnclosures

namespace TwinJacobsthal.Pass168
open scoped BigOperators
open Pass100
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000

noncomputable def correctionDepth (p : ℕ) : ℕ := if p < 542 then 32 else 0

noncomputable def powerTailQ (p : ℕ) : ℚ :=
  ∑ i ∈ Finset.range 32, 1/(p:ℚ)^(i+2)

noncomputable def correctionLower (p : ℕ) : ℤ :=
  ⌊(10^12:ℚ) * powerTailQ p *
    rationalLogLowerPrecise p (logDyadicExponentPrecise p) 32⌋

private theorem correction_lower_sound {p : ℕ} (hp : p.Prime) (hp' : p < 542) :
    (correctionLower p:ℝ)/10^12 ≤
      primePowerTailWeight p (correctionDepth p)*Real.log p := by
  have hl := rationalLogLowerPrecise_le_log (m:=32) hp.pos (le_pow_logDyadicExponentPrecise p)
  have hc : (powerTailQ p:ℝ) = primePowerTailWeight p (correctionDepth p) := by
    simp [powerTailQ,correctionDepth,hp',primePowerTailWeight,Rat.cast_sum]
  have hn : 0 ≤ primePowerTailWeight p (correctionDepth p) := by
    unfold primePowerTailWeight
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hfloor :
      (correctionLower p:ℚ) ≤ (10^12:ℚ)*powerTailQ p *
        rationalLogLowerPrecise p (logDyadicExponentPrecise p) 32 :=
    Int.floor_le _
  have hf : (correctionLower p:ℝ) ≤ (10^12:ℝ)*(powerTailQ p:ℝ)*
      (rationalLogLowerPrecise p (logDyadicExponentPrecise p) 32:ℝ) := by
    exact_mod_cast hfloor
  rw [hc] at hf
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 10^12)).mpr
  have hb := mul_le_mul_of_nonneg_right hl (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^12) hn)
  nlinarith only [hf,hb]

theorem correction_sum_rational :
    753536200000 ≤ ∑ p ∈ (542:ℕ).primesBelow, correctionLower p := by
  decide +kernel

/-- Certified contribution from powers of primes through 541. -/
theorem prime_power_correction_lower {N : ℕ} (hN : 541 ≤ N) :
    (3767681/5000000:ℝ) ≤ ∑ p ∈ (N+1).primesBelow,
      primePowerTailWeight p (correctionDepth p)*Real.log p := by
  have hsub : (542:ℕ).primesBelow ⊆ (N+1).primesBelow := by
    intro p hp
    have h := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,h.2⟩
  have hs := Finset.sum_le_sum (s:=(542:ℕ).primesBelow) (fun _ hp =>
    correction_lower_sound (Nat.prime_of_mem_primesBelow hp) (Nat.lt_of_mem_primesBelow hp))
  rw [← Finset.sum_div,← Int.cast_sum] at hs
  have hq : (753536200000:ℝ) ≤ ((∑ p ∈ (542:ℕ).primesBelow, correctionLower p : ℤ):ℝ) := by
    exact_mod_cast correction_sum_rational
  have hb : (3767681/5000000:ℝ) ≤
      ((∑ p ∈ (542:ℕ).primesBelow, correctionLower p : ℤ):ℝ)/10^12 := by
    linarith only [hq]
  refine hb.trans (hs.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_))
  intro p hp _
  exact mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le))

end
end TwinJacobsthal.Pass168
