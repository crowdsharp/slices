import Pass107.Density
import Pass107.Band
import Pass98.Endpoint

namespace Subcubic.Pass107
open Pass98 Pass97 Pass95 Pass96 Oppermann

private theorem kernel_factor : (10802513/20000000:ℝ) ≤
    (2*Real.log ((381/100:ℝ)-1)-3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-(381/100:ℝ)))/(381/100:ℝ) := by
  have hl : (6457403/6250000:ℝ) ≤ Real.log ((381/100:ℝ)-1) := by
    have h := (Migration419.RationalLog.bounds (281/100) (6457403/6250000) 2 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
    push_cast at h
    norm_num at h ⊢
    exact h
  have he : Real.exp (2-(381/100:ℝ)) ≤ (8182707/50000000:ℝ) := by
    have h := rankin_exp_negative_le_of_rat (t := (181/100)) (B := (8182707/50000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at h
    norm_num at h ⊢
    exact h
  have hp := mul_le_mul exp_euler_gamma_enclosure.2.le he (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 561460/10^6)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<(381/100:ℝ))).mpr
  linarith only [hl,hp]

private theorem endpoint_0 : rankinExplicitLogBound (65528347/10000000) (381/100) ((5/38)*(2193/25)) ≤ (-1091931/500000:ℝ) := by
  have h := endpoint (q := (2193/190)) (s := (381/100)) (I := (254303/10000000)) (E := (1005853023/100000000)) (G := (-1091931/500000))
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem endpoint_1 : rankinExplicitLogBound (65528347/10000000) (381/100) ((5/38)*(8991/100)) ≤ (-26795673/12500000:ℝ) := by
  have h := endpoint (q := (8991/760)) (s := (381/100)) (I := (28325961/100000000)) (E := (1065524897/100000000)) (G := (-26795673/12500000))
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem endpoint_2 : rankinExplicitLogBound (65528347/10000000) (381/100) ((5/38)*(9211/100)) ≤ (-208991453/100000000:ℝ) := by
  have h := endpoint (q := (9211/760)) (s := (381/100)) (I := (216991/390625)) (E := (56451693/5000000)) (G := (-208991453/100000000))
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem band_0 {x : ℝ} {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
    (hx : 1≤x) (hi : inWindow 0 (X x)) (hL : (2193/25:ℝ) ≤ Real.log (X x))
    (hH : Real.log (X x) ≤ (8991/100:ℝ)) :
    (2*(((windowTerms 0).lowerSieve:ℝ)-((windowTerms 0).remainder:ℝ))-weight 0/80)*countScale x ≤ siftedMass 0 x := by
  apply lower_on_band_at_epsilon (s := (381/100)) (G := (-26795673/12500000)) (m := (99624681/100000000)) (b := (10802513/20000000))
    (K := (204477413/50000000)) (B := (3922881/100000000)) (c := (5861287/50000000)) (E := (53647/6250000))
    hlower hform hM hpartial hC hx hi (show siftExponent 0 = (5/38) by norm_num [siftExponent])
    hL hH (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rankin_log_cutoff_bounds.2.trans (by norm_num)) (endpoint_0.trans (by norm_num))
    (endpoint_1.trans (by norm_num))
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (26795673/12500000)) (B := (5861287/50000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num
  · norm_num
  · exact kernel_factor
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (271201/57000)) (B := (53647/6250000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num [weight,windowTerms]

private theorem band_1 {x : ℝ} {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
    (hx : 1≤x) (hi : inWindow 0 (X x)) (hL : (8991/100:ℝ) ≤ Real.log (X x))
    (hH : Real.log (X x) ≤ (9211/100:ℝ)) :
    (2*(((windowTerms 0).lowerSieve:ℝ)-((windowTerms 0).remainder:ℝ))-weight 0/80)*countScale x ≤ siftedMass 0 x := by
  apply lower_on_band_at_epsilon (s := (381/100)) (G := (-208991453/100000000)) (m := (49821371/50000000)) (b := (10802513/20000000))
    (K := (204514483/50000000)) (B := (941901/25000000)) (c := (12369771/100000000)) (E := (152443/20000000))
    hlower hform hM hpartial hC hx hi (show siftExponent 0 = (5/38) by norm_num [siftExponent])
    hL hH (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rankin_log_cutoff_bounds.2.trans (by norm_num)) (endpoint_1.trans (by norm_num))
    (endpoint_2.trans (by norm_num))
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (208991453/100000000)) (B := (12369771/100000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num
  · norm_num
  · exact kernel_factor
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (370629/76000)) (B := (152443/20000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num [weight,windowTerms]

theorem W1_lower_at_epsilon {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110) : AdjustedRow 0 := by
  intro x hx hi
  have hX : (126/100:ℝ)*10^38 ≤ X x := by
    have h := hi.1
    change windowStart ≤ X x at h
    norm_num [windowStart] at h ⊢
    exact h
  have hlog := Real.log_le_log (by norm_num) hX
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at hlog
  have hb : (231/1000:ℝ) ≤ Real.log (126/100:ℝ) := by
    have h := (Migration419.RationalLog.bounds (126/100) (231/1000) 1 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
    push_cast at h
    norm_num at h ⊢
    exact h
  have hL : (2193/25:ℝ) ≤ Real.log (X x) := by norm_num only [Nat.cast_ofNat] at hlog; linarith only [hlog,hb,rankin_log_ten_bounds.1]
  have hX' : X x ≤ (10^40:ℝ) := hi.2
  have hlog' := Real.log_le_log (lt_of_lt_of_le (by norm_num) hX) hX'
  rw [Real.log_pow] at hlog'
  have hH : Real.log (X x) ≤ (9211/100:ℝ) := by norm_num only [Nat.cast_ofNat] at hlog'; linarith only [hlog',rankin_log_ten_bounds.2]
  by_cases h : Real.log (X x) ≤ (8991/100:ℝ)
  · exact band_0 hlower hform hM hpartial hC hx hi hL h
  · exact band_1 hlower hform hM hpartial hC hx hi (le_of_not_ge h) hH

end Subcubic.Pass107
