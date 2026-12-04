import TwinJacobsthal.Pass129StrictSeedBridge
import TwinJacobsthal.Pass129SeedActual

/-! A numerical bound on the actual finite Selberg seed near the stored top row.
The final comparison explicitly records that this bound is still too weak to
certify the stored 11/10^12 allowance. -/
namespace TwinJacobsthal.Pass129
open Pass124 Pass127 Pass128 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

theorem arithmetic_tail_five {q : ℕ} (hq : Real.exp 6000 ≤ (q : ℝ)) :
    1 - Pass107.arithmetic q 5 ≤ 17952/1000000 := by
  have hs := Pass107.signed_five_lower hq
  have h := (Pass107.arithmetic_signed_gap hq (show (5:ℝ) ≤ 5 from le_rfl)).1
  rw [show (q:ℝ)^(5:ℝ)=(q:ℝ)^5 from Real.rpow_natCast ..] at h
  linarith only [hs,h]

theorem arithmetic_tail_fifteen_half {q : ℕ} (hq : Real.exp 6000 ≤ (q : ℝ)) :
    1 - Pass107.arithmetic q (31/2) ≤ 102/(10^11) := by
  have hqr : 1 < (q : ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hb := arithmetic_tail_five hq
  have hm := Pass107.arithmetic_mono hqr.le (by norm_num : (5:ℝ) ≤ 11/2)
  have hs := Pass108.shifted_tail_product hqr (by norm_num : (0:ℝ) ≤ 11/2) 10
  norm_num [Pass108.shiftProduct,Finset.prod_range_succ] at hs
  norm_num
  linarith only [hb,hm,hs]

theorem selberg_top_seed_bound {q : ℕ} (hq : Real.exp 6000 ≤ (q : ℝ)) {x : ℝ}
    (hx : (q : ℝ)^(63/4 : ℝ) ≤ x) :
    (1 / (selbergG2 (strictSievePrimes (q : ℝ)) x : ℝ)) / sieveV q ≤ 1 + 11/(10^10) := by
  have hqr : 1 < (q : ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hcut : (q : ℝ)^(31/2 : ℝ) < x :=
    (Real.rpow_lt_rpow_of_exponent_lt hqr (by norm_num : (31/2:ℝ) < 63/4)).trans_le hx
  have h := strict_seed_from_arithmetic hqr (by norm_num : (0:ℝ) ≤ 31/2) hcut
    (by norm_num : (102/(10^11):ℝ) < 1) (arithmetic_tail_fifteen_half hq)
  exact h.trans (by norm_num)

theorem sqrt_level_top {q : ℕ} (hq : 1 < (q : ℝ)) {level : ℝ}
    (hlevel : (q : ℝ)^(63/2 : ℝ) ≤ level) : (q : ℝ)^(63/4 : ℝ) ≤ Real.sqrt level := by
  apply (Real.le_sqrt (Real.rpow_nonneg (by linarith) _) (by
    exact (Real.rpow_nonneg (by linarith) _).trans hlevel)).mpr
  have he : ((q : ℝ)^(63/4 : ℝ))^2 = (q : ℝ)^(63/2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (q : ℝ))]
    norm_num
  rwa [he]

theorem strictSeed_top_main {q : ℕ} (hq : Real.exp 6000 ≤ (q : ℝ)) {level : ℝ}
    (hlevel : (q : ℝ)^(63/2 : ℝ) ≤ level) :
    ((strictSeed q level).upper.main : ℝ) / sieveV q ≤ 1 + 11/(10^10) := by
  have hqr : 1 < (q : ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hs := sqrt_level_top hqr hlevel
  have hx : 1 < Real.sqrt level :=
    (Real.one_lt_rpow hqr (by norm_num : (0:ℝ) < 63/4)).trans_le hs
  have hf : (strictSeed q level).upper.main =
      1 / selbergG2 (strictSievePrimes (q : ℝ)) (Real.sqrt level) := by
    unfold strictSeed
    simp only [reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hx]
  rw [hf]
  push_cast
  exact selberg_top_seed_bound hq hs

theorem strict_primes_ceiling (z : ℝ) : strictSievePrimes (⌈z⌉₊ : ℝ) = strictSievePrimes z := by
  rw [strict_primes_nat,strict_primes_eq_rough]

theorem sieveV_ceiling (z : ℝ) : sieveV (⌈z⌉₊ : ℝ) = sieveV z := by
  simp only [sieveV_eq_prime_product,strict_primes_ceiling]

/-- The quarter-exponent margin absorbs the ceiling of a real prime cutoff. -/
theorem ceiling_power_slack {z : ℝ} (hz : Real.exp 6000 ≤ z) :
    (⌈z⌉₊ : ℝ)^(31/2 : ℝ) < z^(63/4 : ℝ) := by
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz0 : 0 < z := by linarith
  have hq : (0:ℝ) < ⌈z⌉₊ := hz0.trans_le (Nat.le_ceil z)
  have hlog : 6000 ≤ Real.log z := by
    have h := Real.log_le_log (Real.exp_pos 6000) hz
    simpa using h
  have hceil : (⌈z⌉₊ : ℝ) ≤ 2*z := by
    have h := Nat.ceil_lt_add_one hz0.le
    linarith
  have hlq := Real.log_le_log hq hceil
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hz0.ne'] at hlq
  have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [Real.rpow_def_of_pos hq,Real.rpow_def_of_pos hz0]
  apply Real.exp_lt_exp.mpr
  linarith

theorem selberg_real_top_seed_bound {z x : ℝ} (hz : Real.exp 6000 ≤ z)
    (hx : z^(63/4 : ℝ) ≤ x) :
    (1 / (selbergG2 (strictSievePrimes z) x : ℝ)) / sieveV z ≤ 1 + 11/(10^10) := by
  have hq : Real.exp 6000 ≤ (⌈z⌉₊ : ℝ) := hz.trans (Nat.le_ceil z)
  have hqr : 1 < (⌈z⌉₊ : ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have h := strict_seed_from_arithmetic hqr (by norm_num : (0:ℝ) ≤ 31/2)
    ((ceiling_power_slack hz).trans_le hx) (by norm_num : (102/(10^11):ℝ) < 1)
    (arithmetic_tail_fifteen_half hq)
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  exact h.trans (by norm_num)

theorem strictSeed_real_top_main {z level : ℝ} (hz : Real.exp 6000 ≤ z)
    (hlevel : z^(63/2 : ℝ) ≤ level) :
    ((strictSeed z level).upper.main : ℝ) / sieveV z ≤ 1 + 11/(10^10) := by
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hs : z^(63/4 : ℝ) ≤ Real.sqrt level := by
    apply (Real.le_sqrt (Real.rpow_nonneg (by linarith) _) (by
      exact (Real.rpow_nonneg (by linarith) _).trans hlevel)).mpr
    have he : (z^(63/4 : ℝ))^2 = z^(63/2 : ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ z)]
      norm_num
    rwa [he]
  have hx : 1 < Real.sqrt level :=
    (Real.one_lt_rpow hz1 (by norm_num : (0:ℝ) < 63/4)).trans_le hs
  have hf : (strictSeed z level).upper.main =
      1 / selbergG2 (strictSievePrimes z) (Real.sqrt level) := by
    unfold strictSeed
    simp only [reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hx]
  rw [hf]
  push_cast
  exact selberg_real_top_seed_bound hz hs

theorem stored_top_upper : upper 32256 = D + 11 ∧ upper 32768 = D + 11 := by decide +kernel

/-- A gap between two certified bounds, not a counterexample to the actual seed. -/
theorem seed_bound_exceeds_stored_top :
    (upper 32256 : ℝ) < (D : ℝ) * (1 + 11/(10^10)) := by
  rw [stored_top_upper.1]
  norm_num [D]

end
end TwinJacobsthal.Pass129
