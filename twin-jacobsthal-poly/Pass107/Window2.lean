import Pass107.Density
import Pass107.Band
import Pass98.Endpoint

namespace Subcubic.Pass107
open Pass98 Pass97 Pass95 Pass96 Oppermann

private theorem w2_kernel_factor : (27129377/50000000:ℝ) ≤
    (2*Real.log ((773/200:ℝ)-1)-3*Real.exp (-Real.eulerMascheroniConstant)*(7/25000)*110*Real.exp (2-(773/200:ℝ)))/(773/200:ℝ) := by
  have hl : (21051367/20000000:ℝ) ≤ Real.log ((773/200:ℝ)-1) := by
    have h := (Migration419.RationalLog.bounds (573/200) (21051367/20000000) 2 64 (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
    push_cast at h
    norm_num at h ⊢
    exact h
  have he : Real.exp (2-(773/200:ℝ)) ≤ (15489621/100000000:ℝ) := by
    have h := rankin_exp_negative_le_of_rat (t := (373/200)) (B := (15489621/100000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at h
    norm_num at h ⊢
    exact h
  have hp := mul_le_mul exp_euler_gamma_enclosure.2.le he (Real.exp_pos _).le
    (by norm_num : (0:ℝ) ≤ 561460/10^6)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<(773/200:ℝ))).mpr
  linarith only [hl,hp]

private theorem w2_endpoint_0 : rankinExplicitLogBound (65528347/10000000) (773/200) ((10/77)*(921/10)) ≤ (-112632767/50000000:ℝ) := by
  have h := endpoint (q := (921/77)) (s := (773/200)) (I := (40455551/100000000)) (E := (1093761529/100000000)) (G := (-112632767/50000000))
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem w2_endpoint_1 : rankinExplicitLogBound (65528347/10000000) (773/200) ((10/77)*(2389/25)) ≤ (-215813133/100000000:ℝ) := by
  have h := endpoint (q := (4778/385)) (s := (773/200)) (I := (84305769/100000000)) (E := (299152581/25000000)) (G := (-215813133/100000000))
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem w2_endpoint_2 : rankinExplicitLogBound (65528347/10000000) (773/200) ((10/77)*(4951/50)) ≤ (-101351613/50000000:ℝ) := by
  have h := endpoint (q := (4951/385)) (s := (773/200)) (I := (26356361/20000000)) (E := (163641277/12500000)) (G := (-101351613/50000000))
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num)
  push_cast at h
  norm_num at h ⊢
  exact h

private theorem w2_band_0 {x : ℝ} {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
    (hx : 1≤x) (hi : inWindow 1 (X x)) (hL : (921/10:ℝ) ≤ Real.log (X x))
    (hH : Real.log (X x) ≤ (2389/25:ℝ)) :
    (2*(((windowTerms 1).lowerSieve:ℝ)-((windowTerms 1).remainder:ℝ))-weight 1/80)*countScale x ≤ siftedMass 1 x := by
  apply lower_on_band_at_epsilon (s := (773/200)) (G := (-215813133/100000000)) (m := (6228157/6250000)) (b := (27129377/50000000))
    (K := (416332271/100000000)) (B := (3393069/100000000)) (c := (11554083/100000000)) (E := (71743/10000000))
    hlower hform hM hpartial hC hx hi (show siftExponent 1 = (10/77) by norm_num [siftExponent])
    hL hH (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rankin_log_cutoff_bounds.2.trans (by norm_num)) (w2_endpoint_0.trans (by norm_num))
    (w2_endpoint_1.trans (by norm_num))
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (215813133/100000000)) (B := (11554083/100000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num
  · norm_num
  · exact w2_kernel_factor
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (228101/46200)) (B := (71743/10000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num [weight,windowTerms]

private theorem w2_band_1 {x : ℝ} {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110)
    (hx : 1≤x) (hi : inWindow 1 (X x)) (hL : (2389/25:ℝ) ≤ Real.log (X x))
    (hH : Real.log (X x) ≤ (4951/50:ℝ)) :
    (2*(((windowTerms 1).lowerSieve:ℝ)-((windowTerms 1).remainder:ℝ))-weight 1/80)*countScale x ≤ siftedMass 1 x := by
  apply lower_on_band_at_epsilon (s := (773/200)) (G := (-101351613/50000000)) (m := (49837681/50000000)) (b := (27129377/50000000))
    (K := (104109023/25000000)) (B := (833549/25000000)) (c := (13172587/100000000)) (E := (148993/25000000))
    hlower hform hM hpartial hC hx hi (show siftExponent 1 = (10/77) by norm_num [siftExponent])
    hL hH (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (rankin_log_cutoff_bounds.2.trans (by norm_num)) (w2_endpoint_1.trans (by norm_num))
    (w2_endpoint_2.trans (by norm_num))
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (101351613/50000000)) (B := (13172587/100000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num
  · norm_num
  · exact w2_kernel_factor
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact by
      have h := rankin_exp_negative_le_of_rat (t := (1775027/346500)) (B := (148993/25000000)) (m := 32) (by norm_num) (by norm_num) (by decide +kernel)
      push_cast at h
      norm_num at h ⊢
      exact h
  · norm_num
  · norm_num [weight,windowTerms]

theorem W2_lower_at_epsilon {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hM : TailDensity Real.eulerMascheroniConstant)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : C₂ (7/25000) ≤ 110) : AdjustedRow 1 := by
  intro x hx hi
  have hX : (10^40:ℝ) ≤ X x := hi.1
  have hlog := Real.log_le_log (by norm_num) hX
  rw [Real.log_pow] at hlog
  have hL : (921/10:ℝ) ≤ Real.log (X x) := by norm_num only [Nat.cast_ofNat] at hlog; linarith only [hlog,rankin_log_ten_bounds.1]
  have hX' : X x ≤ (10^43:ℝ) := hi.2
  have hlog' := Real.log_le_log (lt_of_lt_of_le (by norm_num) hX) hX'
  rw [Real.log_pow] at hlog'
  have hH : Real.log (X x) ≤ (4951/50:ℝ) := by norm_num only [Nat.cast_ofNat] at hlog'; linarith only [hlog',rankin_log_ten_bounds.2]
  by_cases h : Real.log (X x) ≤ (2389/25:ℝ)
  · exact w2_band_0 hlower hform hM hpartial hC hx hi hL h
  · exact w2_band_1 hlower hform hM hpartial hC hx hi (le_of_not_ge h) hH

end Subcubic.Pass107
