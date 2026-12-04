import JacobsthalFormal.ZetaStieltjesAnalyticV226
import JacobsthalFormal.FastSharpLogV226
import JacobsthalFormal.ZetaStieltjesCertificateDataV226

/-! Closed-form derivatives of `zetaEulerApprox2 N` at `s = 1`, exact Laurent
identifications `deriv zetaPoleRemoved 1 = Real.eulerMascheroniConstant` and
`deriv (deriv zetaPoleRemoved) 1 = -2 * stieltjesGamma1`, convergence of the
classical Stieltjes sequence `∑_{k=1}^M (log k)/k - (log M)^2/2 -> stieltjesGamma1`
with `O(N^(-3/2))` trapezoidal rate, kernel-checked `N = 256` enclosures for
`gamma` and `gamma_1`, and the tightened 3-decimal bracket `-1.3343 < D = E_w < -1.3320`. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000
namespace JacobsthalFormal
open JacobsthalLean Set Filter
open scoped BigOperators Topology

noncomputable section

private theorem rpow_256_three_halves : (256 : ℝ) ^ (3 / 2 : ℝ) = 4096 := by
  have h16 : (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h16, ← Real.rpow_natCast (16 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
  norm_num

private theorem stieltjesPosSumEval_sound (m : ℕ) {acc out : NIV} {x : ℝ}
    (hacc : Encloses acc x)
    (he : stieltjesPosSumEval m acc = some out) :
    Encloses out (x + ∑ n ∈ Finset.range m, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) := by
  induction m generalizing acc x with
  | zero =>
    simp only [stieltjesPosSumEval, Option.some.injEq, Finset.range_zero,
      Finset.sum_empty, add_zero] at he ⊢
    subst out
    exact hacc
  | succ m ih =>
    simp only [stieltjesPosSumEval, Option.bind_eq_bind, Option.bind_eq_some'] at he
    obtain ⟨l, hl, term, ht, ho⟩ := he
    have ht' := encloses_div (encloses_sharpLogPosNat hl) (encloses_ofNat (m + 1)) ht
    push_cast at ht'
    have h := ih (encloses_add hacc ht') ho
    rw [Finset.sum_range_succ]
    convert h using 1
    ring

/-- Sharp kernel-checked bounds on Euler--Mascheroni `gamma` from `G_256'(1)`. -/
theorem eulerMascheroni_sharp_bounds :
    (57716 / 100000 : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < (57727 / 100000 : ℝ) := by
  have hc := gammaMid257_checked
  unfold gammaMid257Eval at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at hc
  obtain ⟨h, hh, l, hl, s, hs, f, hf, ho⟩ := hc
  have hh' := encloses_harmonicAccEval
    (show Encloses (NIV.ofNat 0) (harmonic 0 : ℝ) by simpa using encloses_ofNat 0) hh
  simp only [Nat.zero_add] at hh'
  have hs' := encloses_sub hh' (encloses_sharpLogPosNat hl) hs
  have hmid := encloses_sub hs' (encloses_frac hf) ho
  have herr := abs_le.mp (eulerMascheroni_gammaMid_error (N := 256) (by norm_num))
  simp only [Nat.cast_ofNat] at herr
  rw [rpow_256_three_halves] at herr
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hmid herr
  have hlo := hmid.1
  have hhi := hmid.2
  change (577214403213888919 : ℝ) ≤
    ((harmonic 257 : ℝ) - Real.log 257 - 1 / 514) * 1000000000000000000 at hlo
  change ((harmonic 257 : ℝ) - Real.log 257 - 1 / 514) * 1000000000000000000 ≤
    (577214403213889681 : ℝ) at hhi
  have heq : eulerMidSeq 257 = (harmonic 257 : ℝ) - Real.log 257 - 1 / 514 := by
    simp only [eulerMidSeq, Nat.cast_ofNat, show (2 : ℝ) * 257 = 514 by norm_num]
  rw [← heq] at hlo hhi
  constructor <;> linarith only [hlo, hhi, herr.1, herr.2]

/-- Certified numerical enclosure `-0.07303 < gamma_1 < -0.07261` for the first
Stieltjes constant from `G_256''(1)` and Cauchy's second-derivative integral bound. -/
theorem stieltjesGamma1_bounds :
    -(7303 / 100000 : ℝ) < stieltjesGamma1 ∧ stieltjesGamma1 < -(7261 / 100000 : ℝ) := by
  have hp := stieltjesPosSumEval_sound 257
    (show Encloses (NIV.ofNat 0) (0 : ℝ) by simpa using encloses_ofNat 0)
    stieltjesPos257_checked
  simp only [zero_add] at hp
  have hs := stieltjesSub257_checked
  unfold stieltjesSub257Eval at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at hs
  obtain ⟨l, hl, sq, hsq, tr, htr, ho⟩ := hs
  have ho_eq : NIV.add sq tr = stieltjesSub257Iv := Option.some.inj ho
  have hl' := encloses_sharpLogPosNat hl
  have hsq' := encloses_div (encloses_mul hl' hl') (encloses_ofNat 2) hsq
  have htr' := encloses_div hl' (encloses_ofNat 514) htr
  have hsub := encloses_add hsq' htr'
  rw [ho_eq] at hsub
  norm_num only [Nat.cast_ofNat] at hp hsub
  have hp_lo := hp.1
  have hp_hi := hp.2
  have hs_lo := hsub.1
  have hs_hi := hsub.2
  change (15334096980849121395 : ℝ) ≤
    (∑ n ∈ Finset.range 257, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 at hp_lo
  change (∑ n ∈ Finset.range 257, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 ≤
    (15334096980849123076 : ℝ) at hp_hi
  change (15406918565847475208 : ℝ) ≤
    ((Real.log 257 * Real.log 257) / 2 + Real.log 257 / 514) * 1000000000000000000 at hs_lo
  change ((Real.log 257 * Real.log 257) / 2 + Real.log 257 / 514) * 1000000000000000000 ≤
    (15406918565847478124 : ℝ) at hs_hi
  have hmid_eq : stieltjesGamma1Mid 257 =
      (∑ n ∈ Finset.range 257, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) -
        ((Real.log 257 * Real.log 257) / 2 + Real.log 257 / 514) := by
    unfold stieltjesGamma1Mid stieltjesGamma1Seq
    simp only [Nat.cast_ofNat, pow_two, show (2 : ℝ) * 257 = 514 by norm_num]
    ring
  have herr := abs_le.mp (stieltjesGamma1_mid_error (N := 256) (by norm_num))
  simp only [Nat.cast_ofNat] at herr
  rw [rpow_256_three_halves] at herr
  norm_num only [Nat.cast_ofNat] at herr
  constructor <;> linarith

/-- Tightened 3-decimal bracket `-1.3343 < D = E_w < -1.3320` combining `G_256'(1)`
with the 2047-cutoff certified prime sum and odd-prime step telescoping. -/
theorem mertensWeightedConstant_sharp_bounds :
    -(13343 / 10000 : ℝ) < mertensWeightedConstant ∧
      mertensWeightedConstant < -(13320 / 10000 : ℝ) := by
  have hsplit := sum_add_tsum_nat_add 2048 mertensWeightedCorrection_summable
  have hpref := mwPrefix2048_sound
  have hp_lo := hpref.1
  have hp_hi := hpref.2
  norm_num [mwPrefix2048, NIV.add, mwBlock0, mwBlock1, mwBlock2, mwBlock3, ivScale] at hp_lo hp_hi
  have htail_nn : 0 ≤ ∑' k : ℕ, mertensWeightedCorrection (k + 2048) :=
    tsum_nonneg (fun k => mertensWeightedCorrection_nonneg (k + 2048))
  have htail_hi := mertensWeightedCorrection_tail2047_upper
  have hγ := eulerMascheroni_sharp_bounds
  unfold mertensWeightedConstant
  rw [← hsplit]
  constructor <;> linarith

theorem mertensWeightedAnalyticConstant_sharp_bounds :
    -(13343 / 10000 : ℝ) < mertensWeightedAnalyticConstant ∧
      mertensWeightedAnalyticConstant < -(13320 / 10000 : ℝ) := by
  simpa only [mertensWeightedAnalyticConstant_eq_seriesConstant] using
    mertensWeightedConstant_sharp_bounds

end
end JacobsthalFormal
