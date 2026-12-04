import Analytic92

namespace TwinBrunSieve.Certificate97
open Certificate76 Certificate90Fourier MeasureTheory Set
open private square_loss from Pass90AngularWindow

noncomputable def cutoffFraction (x y Q : ℝ) : ℝ :=
  ((⌊Q⌋₊+1 : ℕ) : ℝ) / ((twinPrimeInterval x y).card : ℝ)

/-- Keep the actual angular frequency in the discrepancy loss. -/
theorem frequency_energy {x y Q w : ℝ} (hy : 0 < y) (hQ : 3 ≤ Q)
    (hn : (twinPrimeInterval x y).Nonempty) :
    ((twinPrimeInterval x y).card : ℝ)^2 *
      (‖uniformPeak w‖^2 - 2*(|w| * twinDiscrepancy x y + cutoffFraction x y Q)) ≤
        realEnergy (centers x y Q) (w/angularScale y) := by
  let Z := ((twinPrimeInterval x y).card : ℝ)
  let P := ‖sieveFourierPolynomial (centers x y Q) (fun _ => 1)
    ((w/angularScale y : ℝ) : AddCircle (1 : ℝ))‖
  have hZ : 0 < Z := by dsimp [Z]; exact_mod_cast (Finset.card_pos.mpr hn)
  have hu := sifted_peak_lower hy hQ hn (w/angularScale y)
  have he : 2*Real.pi*(w/angularScale y)*y/6 = w := by
    unfold angularScale; field_simp [Real.pi_ne_zero,hy.ne']; ring
  dsimp only at hu
  rw [he] at hu
  have hd : 0 ≤ twinDiscrepancy x y := integral_nonneg fun _ => abs_nonneg _
  have hk : 0 ≤ cutoffFraction x y Q := div_nonneg (Nat.cast_nonneg _) hZ.le
  have hl := add_nonneg (mul_nonneg (abs_nonneg w) hd) hk
  have hb : ‖uniformPeak w‖-(|w| * twinDiscrepancy x y+cutoffFraction x y Q) ≤ P/Z := by
    apply (le_div_iff₀ hZ).mpr
    change Z*(‖uniformPeak w‖-|w| * twinDiscrepancy x y) - _ ≤ P at hu
    unfold cutoffFraction
    change (‖uniformPeak w‖-(|w| * twinDiscrepancy x y+_/Z))*Z ≤ P
    rw [sub_mul,add_mul,div_mul_cancel₀ _ hZ.ne']
    linarith only [hu]
  have sq := square_loss (norm_nonneg _) (uniformPeak_norm_le_one w)
    (div_nonneg (norm_nonneg _) hZ.le) hl hb
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos hZ)] at sq
  exact (mul_comm _ _).le.trans sq

private theorem integrated_loss (b d k : ℝ) :
    (∫ w in (0 : ℝ)..b, 2*(w*d+k)) = b^2*d+2*b*k := by
  have hi : IntervalIntegrable (fun w : ℝ => w*d) volume 0 b := by
    exact (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi
      (intervalIntegrable_const), intervalIntegral.integral_mul_const,
    integral_id, intervalIntegral.integral_const]
  simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero,smul_eq_mul]
  ring

/-- Integrating frequency before bounding gives the quadratic loss b^2*D + 2*b*k. -/
theorem quadratic_window_lower {x y Q r b : ℝ} (hy : 0 < y) (hQ : 3 ≤ Q)
    (hn : (twinPrimeInterval x y).Nonempty) (hb : 0 ≤ b) (hb16 : b ≤ 16)
    (hfit : b/angularScale y ≤ r) (hr : r ≤ 1/2) :
    ((twinPrimeInterval x y).card : ℝ)^2/(Real.pi*(y/6)) *
      (peakPrimitive b - b^2*twinDiscrepancy x y - 2*b*cutoffFraction x y Q) ≤
        originEnergy (centers x y Q) r := by
  let Z := ((twinPrimeInterval x y).card : ℝ)
  let d := twinDiscrepancy x y
  let k := cutoffFraction x y Q
  let c := angularScale y
  have hc : 0 < c := by dsimp [c,angularScale]; positivity
  have hi := truncated_half_arc (div_nonneg hb hc.le) hfit hr (centers x y Q)
  have hloss : Continuous (fun w : ℝ => 2*(w*d+k)) := by fun_prop
  have ht := intervalIntegral.integral_mono_on (μ:=volume) hb
    (f:=fun w => Z^2*(‖uniformPeak w‖^2-2*(w*d+k)))
    (g:=fun w => realEnergy (centers x y Q) (w/c))
    ((continuous_const.mul ((uniformPeak_continuous.norm.pow 2).sub hloss)).intervalIntegrable _ _)
    (((realEnergy_continuous _).comp (continuous_id.div_const c)).intervalIntegrable _ _)
    (fun w hw => by simpa only [abs_of_nonneg hw.1] using frequency_energy (w:=w) hy hQ hn)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((uniformPeak_continuous.norm.pow 2).intervalIntegrable _ _)
      (hloss.intervalIntegrable _ _), integrated_loss,
    intervalIntegral.integral_comp_div _ hc.ne'] at ht
  have hp := peakPrimitive_lower hb hb16
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb] at hp
  simp only [zero_div,smul_eq_mul] at ht
  have hle : Z^2*(peakPrimitive b-b^2*d-2*b*k) ≤
      c*(∫ u in (0 : ℝ)..b/c, realEnergy (centers x y Q) u) := by
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg Z)
    linarith only [hp]
  apply le_trans _ hi
  have hle' := (div_le_iff₀ hc).mpr (by simpa only [mul_comm c] using hle)
  change Z^2/(Real.pi*(y/6))*(peakPrimitive b-b^2*d-2*b*k) ≤ _
  calc
    _ = 2*(Z^2*(peakPrimitive b-b^2*d-2*b*k)/c) := by dsimp [c,angularScale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (by norm_num)
end TwinBrunSieve.Certificate97
