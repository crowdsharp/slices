import Pass107.Density
import Pass107.ExtendedCriterion

namespace Subcubic.Pass107
open Pass97 Pass95 Pass96 Oppermann

theorem W6_lower_at_epsilon {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110) :
    AdjustedRow 5 := by
  let s : ℝ := 841/200
  have hlog : (116471209/100000000:ℝ) ≤ Real.log (s-1) := by
    have h := (Migration419.RationalLog.bounds (641/200) (116471209/100000000) 2 72
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
    push_cast at h
    norm_num [s] at h ⊢
    exact h
  have hexp : Real.exp (2-s) ≤ 11025053/100000000 := by
    rw [show 2-s = -(s-2) by ring]
    apply expNegative_le_of_partial (m := 22) (by norm_num [s]) (by norm_num)
    norm_num [s,expPositivePartial,Finset.sum_range_succ,Nat.factorial]
  have hp := mul_le_mul exp_euler_gamma_enclosure.2.le hexp (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 561460/10^6)
  have hN : (1266419/5000:ℝ) ≤ Real.log (10^110:ℝ) ∧ Real.log (10^110:ℝ) ≤ 2532849/10000 := by
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]
    constructor <;> linarith only [rankin_log_ten_bounds.1,rankin_log_ten_bounds.2]
  apply extended_lower_row_at_epsilon (s := s) (l := 1266419/40500) (m := 1561701/1562500) (b := 55270333/100000000)
    (K := 223730383/50000000) (B := 246633/50000000) hlower hform hM hpartial hC (by norm_num [s]) (by norm_num [s])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · apply (le_div_iff₀ (by norm_num [s] : 0<s)).mpr
    change _ ≤ 2*(Real.log (s-1)+correction (s-4)) -
      3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-s)
    dsimp [s,correction] at *
    linarith only [hp,hlog]
  · intro x h
    have hX : (10^110:ℝ) ≤ X x := h.1
    have hL := hN.1.trans (Real.log_le_log (by norm_num) hX)
    rw [level, Real.log_rpow (lt_of_lt_of_le (by norm_num) hX)]
    change _ ≤ (10/81)*Real.log (X x)
    linarith only [hL]
  · norm_num [siftExponent]
  · norm_num
  · intro x hx h
    have hX : (10^110:ℝ) ≤ X x := h.1
    apply remainder_bound (a := 10/81) (s := s) (N := (10^110:ℝ)) (L := 1266419/5000) (H := 2532849/10000) (E := 4929537/50000000000)
      hx (by norm_num) hX (by norm_num) (by norm_num [s])
      (le_trans (by norm_num) (window_sifting_level 5 h).le) (by norm_num) hN.1 hN.2
      (by norm_num [s]) (by norm_num [s]) _ (by norm_num)
    apply expNegative_le_of_partial (m := 42) (by norm_num [s]) (by norm_num)
    norm_num [s,expPositivePartial,Finset.sum_range_succ,Nat.factorial]
  · norm_num [weight,windowTerms]

theorem W7_lower_at_epsilon {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110) :
    AdjustedRow 6 := by
  let s : ℝ := 4347/1000
  have hlog : (60403221/50000000:ℝ) ≤ Real.log (s-1) := by
    have h := (Migration419.RationalLog.bounds (3347/1000) (60403221/50000000) 2 72
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
    push_cast at h
    norm_num [s] at h ⊢
    exact h
  have hexp : Real.exp (2-s) ≤ 956557/10000000 := by
    rw [show 2-s = -(s-2) by ring]
    apply expNegative_le_of_partial (m := 22) (by norm_num [s]) (by norm_num)
    norm_num [s,expPositivePartial,Finset.sum_range_succ,Nat.factorial]
  have hp := mul_le_mul exp_euler_gamma_enclosure.2.le hexp (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 561460/10^6)
  have hN : (1496677/2500:ℝ) ≤ Real.log (10^260:ℝ) ∧ Real.log (10^260:ℝ) ≤ 2993367/5000 := by
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]
    constructor <;> linarith only [rankin_log_ten_bounds.1,rankin_log_ten_bounds.2]
  apply extended_lower_row_at_epsilon (s := s) (l := 1496677/20250) (m := 49995423/50000000) (b := 27754591/50000000)
    (K := 89916643/20000000) (B := 907/625000) hlower hform hM hpartial hC (by norm_num [s]) (by norm_num [s])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · apply (le_div_iff₀ (by norm_num [s] : 0<s)).mpr
    change _ ≤ 2*(Real.log (s-1)+correction (s-4)) -
      3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-s)
    dsimp [s,correction] at *
    linarith only [hp,hlog]
  · intro x h
    have hX : (10^260:ℝ) ≤ X x := h.1
    have hL := hN.1.trans (Real.log_le_log (by norm_num) hX)
    rw [level, Real.log_rpow (lt_of_lt_of_le (by norm_num) hX)]
    change _ ≤ (10/81)*Real.log (X x)
    linarith only [hL]
  · norm_num [siftExponent]
  · norm_num
  · intro x hx h
    have hX : (10^260:ℝ) ≤ X x := h.1
    apply remainder_bound (a := 10/81) (s := s) (N := (10^260:ℝ)) (L := 1496677/2500) (H := 2993367/5000) (E := 613579/50000000000)
      hx (by norm_num) hX (by norm_num) (by norm_num [s])
      (le_trans (by norm_num) (window_sifting_level 6 h).le) (by norm_num) hN.1 hN.2
      (by norm_num [s]) (by norm_num [s]) _ (by norm_num)
    apply expNegative_le_of_partial (m := 42) (by norm_num [s]) (by norm_num)
    norm_num [s,expPositivePartial,Finset.sum_range_succ,Nat.factorial]
  · norm_num [weight,windowTerms]

theorem W8_lower_at_epsilon {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110) :
    AdjustedRow 7 := by
  let s : ℝ := 1109/250
  have hlog : (308577/250000:ℝ) ≤ Real.log (s-1) := by
    have h := (Migration419.RationalLog.bounds (859/250) (308577/250000) 2 72
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
    push_cast at h
    norm_num [s] at h ⊢
    exact h
  have hexp : Real.exp (2-s) ≤ 437551/5000000 := by
    rw [show 2-s = -(s-2) by ring]
    apply expNegative_le_of_partial (m := 22) (by norm_num [s]) (by norm_num)
    norm_num [s,expPositivePartial,Finset.sum_range_succ,Nat.factorial]
  have hp := mul_le_mul exp_euler_gamma_enclosure.2.le hexp (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 561460/10^6)
  have hN : (345387/200:ℝ) ≤ Real.log (10^750:ℝ) ∧ Real.log (10^750:ℝ) ≤ 690777/400 := by
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]
    constructor <;> linarith only [rankin_log_ten_bounds.1,rankin_log_ten_bounds.2]
  apply extended_lower_row_at_epsilon (s := s) (l := 115129/540) (m := 999989/1000000) (b := 11124753/20000000)
    (K := 22527377/5000000) (B := 40459/100000000) hlower hform hM hpartial hC (by norm_num [s]) (by norm_num [s])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · apply (le_div_iff₀ (by norm_num [s] : 0<s)).mpr
    change _ ≤ 2*(Real.log (s-1)+correction (s-4)) -
      3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-s)
    dsimp [s,correction] at *
    linarith only [hp,hlog]
  · intro x h
    have hX : (10^750:ℝ) ≤ X x := h
    have hL := hN.1.trans (Real.log_le_log (by norm_num) hX)
    rw [level, Real.log_rpow (lt_of_lt_of_le (by norm_num) hX)]
    change _ ≤ (10/81)*Real.log (X x)
    linarith only [hL]
  · norm_num [siftExponent]
  · norm_num
  · intro x hx h
    have hX : (10^750:ℝ) ≤ X x := h
    apply remainder_bound (a := 10/81) (s := s) (N := (10^750:ℝ)) (L := 345387/200) (H := 690777/400) (E := 118603/100000000000)
      hx (by norm_num) hX (by norm_num) (by norm_num [s])
      (le_trans (by norm_num) (window_sifting_level 7 h).le) (by norm_num) hN.1 hN.2
      (by norm_num [s]) (by norm_num [s]) _ (by norm_num)
    apply expNegative_le_of_partial (m := 42) (by norm_num [s]) (by norm_num)
    norm_num [s,expPositivePartial,Finset.sum_range_succ,Nat.factorial]
  · norm_num [weight,windowTerms]

end Subcubic.Pass107
