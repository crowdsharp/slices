import Pass107.Density
import Pass107.LowerCriterion
import Pass97.ScalarBounds

namespace Subcubic.Pass107
open Pass97 Pass95 Pass96 Oppermann

/-- W4 uses an independent lower-sieve level s = 197/50. -/
theorem W4_lower_at_epsilon {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110) :
    AdjustedRow 3 := by
  let s : ℝ := 197/50
  have hlog : (1078409/1000000 : ℝ) ≤ Real.log (s-1) := by
    have h := (Migration419.RationalLog.bounds (147/50) (1078409/1000000) 2 56
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
    push_cast at h
    norm_num [s] at h ⊢
    exact h
  have hexp : Real.exp (2-s) ≤ 28741/200000 := by
    rw [show 2-s = -(s-2) by ring]
    apply expNegative_le_of_partial (m := 20) (by norm_num [s]) (by norm_num)
    norm_num [s, expPositivePartial, Finset.sum_range_succ, Nat.factorial]
  have hprod := mul_le_mul exp_euler_gamma_enclosure.2.le hexp (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 561460/10^6)
  have hbr : (6819/12500 : ℝ) ≤ (2*Real.log (s-1) -
      3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-s))/s := by
    apply (le_div_iff₀ (by norm_num [s] : 0 < s)).mpr
    dsimp [s] at *
    linarith only [hprod,hlog]
  have hN : (345387/3125:ℝ) ≤ Real.log (10^48:ℝ) ∧ Real.log (10^48:ℝ) ≤ 690777/6250 := by
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]
    constructor <;> linarith only [rankin_log_ten_bounds.1,rankin_log_ten_bounds.2]
  apply closed_lower_row_at_epsilon (s := s) (K := 43527/10000) (B := 411/20000) hlower hform hM hpartial hC
    (by norm_num [s]) (by norm_num [s]) (by norm_num)
  · have hh := (le_div_iff₀ (by norm_num [s] : 0 < s)).mp hbr
    dsimp [s] at hh ⊢; linarith only [hh]
  · intro x _ h
    have hN' : (10^48:ℝ) ≤ X x := h.1
    have hL := hN.1.trans (Real.log_le_log (by norm_num) hN')
    apply kernel_bound (a := 1/8) (s := s) (l := 2763/200) (m := 49869/50000) (b := 6819/12500)
      (lt_of_lt_of_le (by norm_num) hN') (by norm_num) (by norm_num [s])
      (by norm_num) (by linarith only [hL]) (by norm_num) (by norm_num) hbr (by norm_num) (by norm_num)
  · intro x hx h
    have hN' : (10^48:ℝ) ≤ X x := h.1
    apply remainder_bound (a := 1/8) (s := s) (N := (10^48:ℝ)) (L := 345387/3125) (H := 690777/6250) (E := 941/1000000)
      hx (by norm_num) hN' (by norm_num) (by norm_num [s])
      (le_trans (by norm_num) (window_sifting_level 3 h).le) (by norm_num) hN.1 hN.2
      (by norm_num [s]) (by norm_num [s]) _ (by norm_num)
    apply expNegative_le_of_partial (m := 32) (by norm_num [s]) (by norm_num)
    norm_num [s,expPositivePartial,Finset.sum_range_succ,Nat.factorial]
  · norm_num [weight,windowTerms]

/-- W5 uses an independent lower-sieve level s = 3993/1000. -/
theorem W5_lower_at_epsilon {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110) :
    AdjustedRow 4 := by
  let s : ℝ := 3993/1000
  have hlog : (5481381/5000000 : ℝ) ≤ Real.log (s-1) := by
    have h := (Migration419.RationalLog.bounds (2993/1000) (5481381/5000000) 2 56
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
    push_cast at h
    norm_num [s] at h ⊢
    exact h
  have hexp : Real.exp (2-s) ≤ 68143/500000 := by
    rw [show 2-s = -(s-2) by ring]
    apply expNegative_le_of_partial (m := 20) (by norm_num [s]) (by norm_num)
    norm_num [s, expPositivePartial, Finset.sum_range_succ, Nat.factorial]
  have hprod := mul_le_mul exp_euler_gamma_enclosure.2.le hexp (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 561460/10^6)
  have hbr : (8552/15625 : ℝ) ≤ (2*Real.log (s-1) -
      3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-s))/s := by
    apply (le_div_iff₀ (by norm_num [s] : 0 < s)).mpr
    dsimp [s] at *
    linarith only [hprod,hlog]
  have hN : (6562353/50000:ℝ) ≤ Real.log (10^57:ℝ) ∧ Real.log (10^57:ℝ) ≤ 13124763/100000 := by
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]
    constructor <;> linarith only [rankin_log_ten_bounds.1,rankin_log_ten_bounds.2]
  apply closed_lower_row_at_epsilon (s := s) (K := 54631/12500) (B := 15751/1000000) hlower hform hM hpartial hC
    (by norm_num [s]) (by norm_num [s]) (by norm_num)
  · have hh := (le_div_iff₀ (by norm_num [s] : 0 < s)).mp hbr
    dsimp [s] at hh ⊢; linarith only [hh]
  · intro x _ h
    have hN' : (10^57:ℝ) ≤ X x := h.1
    have hL := hN.1.trans (Real.log_le_log (by norm_num) hN')
    apply kernel_bound (a := 1/8) (s := s) (l := 3281/200) (m := 499071/500000) (b := 8552/15625)
      (lt_of_lt_of_le (by norm_num) hN') (by norm_num) (by norm_num [s])
      (by norm_num) (by linarith only [hL]) (by norm_num) (by norm_num) hbr (by norm_num) (by norm_num)
  · intro x hx h
    have hN' : (10^57:ℝ) ≤ X x := h.1
    apply remainder_bound (a := 1/8) (s := s) (N := (10^57:ℝ)) (L := 6562353/50000) (H := 13124763/100000) (E := 243/400000)
      hx (by norm_num) hN' (by norm_num) (by norm_num [s])
      (le_trans (by norm_num) (window_sifting_level 4 h).le) (by norm_num) hN.1 hN.2
      (by norm_num [s]) (by norm_num [s]) _ (by norm_num)
    apply expNegative_le_of_partial (m := 32) (by norm_num [s]) (by norm_num)
    norm_num [s,expPositivePartial,Finset.sum_range_succ,Nat.factorial]
  · norm_num [weight,windowTerms]

end Subcubic.Pass107
