import Subcubic.ExtendedSieveCalculus
import Subcubic.LogRationalLower

/-! A shorter alternative to the manuscript's sixteen-cell monotonicity
certificate: the derivative numerator is increasing, and one exact sixteen-
step lower sum certifies that its value at 5 is below -1/100. -/
namespace Subcubic
open Set
open scoped BigOperators

theorem sieveIntegrand_rational_lower {t : ℝ} (ht : 2 ≤ t) :
    2*((t-2)/t+((t-2)/t)^3/3)/t ≤ sieveIntegrand t := by
  have h := log_two_term_lower (show 1 ≤ t-1 by linarith)
  dsimp [sieveIntegrand]
  apply div_le_div_of_nonneg_right _ (by linarith)
  simpa only [show t-1-1=t-2 by ring, show t-1+1=t by ring] using h

theorem sieve_endpoint_rational_sum :
    (77/200:ℝ) < ∑ j ∈ Finset.range 16,
      (1/8)*(2*((gridPoint 2 (1/8) j-2)/gridPoint 2 (1/8) j+
        ((gridPoint 2 (1/8) j-2)/gridPoint 2 (1/8) j)^3/3)/gridPoint 2 (1/8) j) := by
  norm_num [gridPoint, Finset.sum_range_succ]

theorem sieveNumerator_five_lower : (277/200:ℝ) < sieveNumerator 5 := by
  have hc : ContinuousOn sieveIntegrand (Icc 2 (gridPoint 2 (1/8) 16)) := by
    intro t ht
    exact (sieveIntegrand_continuousAt (by linarith [ht.1])).continuousWithinAt
  have hg := (increasing_grid_enclosure (by norm_num : 0<(16:ℕ))
    (by norm_num : 0<(1/8:ℝ)) hc (by norm_num [gridPoint]; exact sieveIntegrand_strictMono)).1
  have hs := Finset.sum_le_sum (s := Finset.range 16)
    (fun j _ => mul_le_mul_of_nonneg_left
      (sieveIntegrand_rational_lower (t := gridPoint 2 (1/8) j)
        (by dsimp [gridPoint]; nlinarith [(show (0:ℝ) ≤ j from Nat.cast_nonneg j)])) (by norm_num : 0≤(1/8:ℝ)))
  have hh := sieve_endpoint_rational_sum.trans_le hs
  have hi := hh.trans hg
  norm_num [gridPoint] at hi
  norm_num [sieveNumerator]
  linarith

theorem sieveDerivativeNumerator_five_negative :
    sieveDerivativeNumerator 5 < (-1/100:ℝ) := by
  have hn := sieveNumerator_five_lower
  have hl := log_three_lt_eleven_tenths
  norm_num [sieveDerivativeNumerator]
  linarith

theorem sieveDerivativeNumerator_negative {u : ℝ} (hu : u ∈ Icc 3 5) :
    sieveDerivativeNumerator u < (-1/100:ℝ) :=
  (sieveDerivativeNumerator_strictMono.monotoneOn hu (by norm_num) hu.2).trans_lt
    sieveDerivativeNumerator_five_negative

theorem extendedSieveF_strictAnti : StrictAntiOn extendedSieveF (Icc 3 5) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun u hu => (extendedSieveF_hasDerivAt hu.1).continuousAt.continuousWithinAt)
  intro u hu
  rw [interior_Icc] at hu
  rw [(extendedSieveF_hasDerivAt hu.1.le).deriv]
  have hneg := sieveDerivativeNumerator_negative (show u ∈ Icc 3 5 from ⟨hu.1.le, hu.2.le⟩)
  exact div_neg_of_neg_of_pos (by linarith)
    (sq_pos_of_pos (by linarith [hu.1]))

theorem extendedSieveF_pos {u : ℝ} (hu : 3 ≤ u) : 0 < extendedSieveF u :=
  div_pos (by linarith [sieveNumerator_one_le hu]) (by linarith)

theorem sieveNumerator_three : sieveNumerator 3 = 1 := by
  norm_num [sieveNumerator]

theorem extendedSieveF_three : extendedSieveF 3 = 1/3 := by
  rw [extendedSieveF, sieveNumerator_three]

theorem extendedSieveF_le_third {u : ℝ} (hu : u ∈ Icc 3 5) : extendedSieveF u ≤ 1/3 := by
  rw [← extendedSieveF_three]
  exact extendedSieveF_strictAnti.antitoneOn (by norm_num) hu hu.1

theorem sieve_auxiliary_strictMono :
    StrictMonoOn (fun u : ℝ => u*Real.log (u-2)/(u-1)) (Icc 3 5) := by
  intro u hu v hv huv
  have hD := sieveDerivativeNumerator_strictMono hu hv huv
  have hA := sieveNumerator_strictMono hu hv huv
  dsimp [sieveDerivativeNumerator] at hD
  linarith

theorem extendedSieveF_derivative_upper {u : ℝ} (hu : u ∈ Icc 3 5) :
    deriv extendedSieveF u < -1/(100*u^2) := by
  rw [(extendedSieveF_hasDerivAt hu.1).deriv]
  have h := div_lt_div_of_pos_right (sieveDerivativeNumerator_negative hu)
    (sq_pos_of_pos (show 0<u by linarith [hu.1]))
  convert h using 1 <;> ring

end Subcubic
