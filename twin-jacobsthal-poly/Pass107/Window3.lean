import Pass107.Density
import Pass107.Band
import Pass98.Endpoint

namespace Subcubic.Pass107
open Pass98 Pass97 Pass95 Pass96 Oppermann

private theorem w3_kernel_factor : (27320087/50000000:ℝ) ≤
    (2*Real.log ((793/200:ℝ)-1)-3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-(793/200:ℝ)))/(793/200:ℝ) := by
  have hl : (108687703/100000000:ℝ) ≤ Real.log ((793/200:ℝ)-1) := by
    have h := (Migration419.RationalLog.bounds (593/200) (108687703/100000000) 2 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
    push_cast at h
    norm_num at h ⊢
    exact h
  have he : Real.exp (2-(793/200:ℝ)) ≤ (14015589/100000000:ℝ) := by
    have h := rankin_exp_negative_le_of_rat (t := (393/200)) (B := (14015589/100000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at h
    norm_num at h ⊢
    exact h
  have hp := mul_le_mul exp_euler_gamma_enclosure.2.le he (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 561460/10^6)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<(793/200:ℝ))).mpr
  linarith only [hl,hp]

private theorem w3_endpoint_0 : rankinExplicitLogBound (65528347/10000000) (793/200) ((10/79)*(9901/100)) ≤ (-29710241/12500000:ℝ) := by
  have h := endpoint (q := (9901/790)) (s := (793/200)) (I := (24219117/25000000)) (E := (1226294703/100000000)) (G := (-29710241/12500000))
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem w3_endpoint_1 : rankinExplicitLogBound (65528347/10000000) (793/200) ((10/79)*(10477/100)) ≤ (-107043999/50000000:ℝ) := by
  have h := endpoint (q := (10477/790)) (s := (793/200)) (I := (177658341/100000000)) (E := (709406049/50000000)) (G := (-107043999/50000000))
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem w3_endpoint_2 : rankinExplicitLogBound (65528347/10000000) (793/200) ((10/79)*(11053/100)) ≤ (-7158171/4000000:ℝ) := by
  have h := endpoint (q := (11053/790)) (s := (793/200)) (I := (134940489/50000000)) (E := (1641553017/100000000)) (G := (-7158171/4000000))
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem w3_band_0 {x : ℝ} {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
    (hx : 1≤x) (hi : inWindow 2 (X x)) (hL : (9901/100:ℝ) ≤ Real.log (X x))
    (hH : Real.log (X x) ≤ (10477/100:ℝ)) :
    (2*(((windowTerms 2).lowerSieve:ℝ)-((windowTerms 2).remainder:ℝ))-weight 2/80)*countScale x ≤ siftedMass 2 x := by
  apply lower_on_band_at_epsilon (s := (793/200)) (G := (-107043999/50000000)) (m := (49840839/50000000)) (b := (27320087/50000000))
    (K := (215141657/50000000)) (B := (1274909/50000000)) (c := (91837/781250)) (E := (492929/100000000))
    hlower hform hM hpartial hC hx hi (show siftExponent 2 = (10/79) by norm_num [siftExponent])
    hL hH (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rankin_log_cutoff_bounds.2.trans (by norm_num)) (w3_endpoint_0.trans (by norm_num))
    (w3_endpoint_1.trans (by norm_num))
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (107043999/50000000)) (B := (91837/781250)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num
  · norm_num
  · exact w3_kernel_factor
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (7554463/1422000)) (B := (492929/100000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num [weight,windowTerms]

private theorem w3_band_1 {x : ℝ} {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
    (hx : 1≤x) (hi : inWindow 2 (X x)) (hL : (10477/100:ℝ) ≤ Real.log (X x))
    (hH : Real.log (X x) ≤ (11053/100:ℝ)) :
    (2*(((windowTerms 2).lowerSieve:ℝ)-((windowTerms 2).remainder:ℝ))-weight 2/80)*countScale x ≤ siftedMass 2 x := by
  apply lower_on_band_at_epsilon (s := (793/200)) (G := (-7158171/4000000)) (m := (99715717/100000000)) (b := (27320087/50000000))
    (K := (215215123/50000000)) (B := (1407331/50000000)) (c := (16703653/100000000)) (E := (90469/25000000))
    hlower hform hM hpartial hC hx hi (show siftExponent 2 = (10/79) by norm_num [siftExponent])
    hL hH (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rankin_log_cutoff_bounds.2.trans (by norm_num)) (w3_endpoint_1.trans (by norm_num))
    (w3_endpoint_2.trans (by norm_num))
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (7158171/4000000)) (B := (16703653/100000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num
  · norm_num
  · exact w3_kernel_factor
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (7993951/1422000)) (B := (90469/25000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num [weight,windowTerms]

theorem W3_lower_at_epsilon {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110) : AdjustedRow 2 := by
  intro x hx hi
  have hX : (10^43:ℝ) ≤ X x := hi.1
  have hlog := Real.log_le_log (by norm_num) hX
  rw [Real.log_pow] at hlog
  have hL : (9901/100:ℝ) ≤ Real.log (X x) := by norm_num only [Nat.cast_ofNat] at hlog; linarith only [hlog,rankin_log_ten_bounds.1]
  have hX' : X x ≤ (10^48:ℝ) := hi.2
  have hlog' := Real.log_le_log (lt_of_lt_of_le (by norm_num) hX) hX'
  rw [Real.log_pow] at hlog'
  have hH : Real.log (X x) ≤ (11053/100:ℝ) := by norm_num only [Nat.cast_ofNat] at hlog'; linarith only [hlog',rankin_log_ten_bounds.2]
  by_cases h : Real.log (X x) ≤ (10477/100:ℝ)
  · exact w3_band_0 hlower hform hM hpartial hC hx hi hL h
  · exact w3_band_1 hlower hform hM hpartial hC hx hi (le_of_not_ge h) hH

end Subcubic.Pass107
