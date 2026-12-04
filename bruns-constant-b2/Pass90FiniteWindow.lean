import Pass90AngularWindow

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
open private square_loss from Pass90AngularWindow

noncomputable def finiteLoss (x y Q : ℝ) := 4*twinDiscrepancy x y +
  ((⌊Q⌋₊+1:ℕ):ℝ)/((twinPrimeInterval x y).card:ℝ)

theorem finite_angular_energy_at {x y Q w : ℝ} (hy : 0<y) (hQ : 3≤Q) (hn : (twinPrimeInterval x y).Nonempty)
    (hw : |w|≤4) :
    ((twinPrimeInterval x y).card:ℝ)^2 * (‖uniformPeak w‖^2-2*finiteLoss x y Q)
      ≤ realEnergy (centers x y Q) (w/angularScale y) := by
  let Z := ((twinPrimeInterval x y).card:ℝ)
  let P := ‖sieveFourierPolynomial (centers x y Q) (fun _ => 1) ((w/angularScale y:ℝ):AddCircle (1:ℝ))‖
  have hZ : 0<Z := by dsimp [Z]; exact_mod_cast (Finset.card_pos.mpr hn)
  have hu := sifted_peak_lower hy hQ hn (w/angularScale y)
  have he : 2*Real.pi*(w/angularScale y)*y/6=w := by
    unfold angularScale; field_simp [Real.pi_ne_zero,hy.ne']; ring
  dsimp only at hu
  rw [he] at hu
  have hd : 0≤twinDiscrepancy x y := integral_nonneg fun _ => abs_nonneg _
  have hl : 0≤finiteLoss x y Q := add_nonneg (mul_nonneg (by norm_num) hd) (div_nonneg (Nat.cast_nonneg _) hZ.le)
  have hb : ‖uniformPeak w‖-finiteLoss x y Q ≤ P/Z := by
    apply (le_div_iff₀ hZ).mpr
    have hk := mul_le_mul_of_nonneg_right hw hd
    have hi := mul_le_mul_of_nonneg_left hk hZ.le
    change Z*(‖uniformPeak w‖-|w| * twinDiscrepancy x y) - _ ≤ P at hu
    unfold finiteLoss
    change (‖uniformPeak w‖-(4*twinDiscrepancy x y + _/Z))*Z ≤ P
    rw [sub_mul,add_mul,div_mul_cancel₀ _ hZ.ne']
    linarith only [hu,hi]
  have sq := square_loss (norm_nonneg _) (uniformPeak_norm_le_one w) (div_nonneg (norm_nonneg _) hZ.le) hl hb
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos hZ)] at sq
  exact (mul_comm _ _).le.trans sq

/-- Lower energy for the actual mod-six centers on a fixed angular frequency subinterval. -/
theorem finite_window_lower {x y Q r b : ℝ} (hy : 0<y) (hQ : 3≤Q) (hn : (twinPrimeInterval x y).Nonempty)
    (hb : 0≤b) (hb4 : b≤4) (hfit : b/angularScale y≤r) (hr : r≤1/2) :
    ((twinPrimeInterval x y).card:ℝ)^2/(Real.pi*(y/6)) * (peakPrimitive b - 2*b*finiteLoss x y Q)
      ≤ originEnergy (centers x y Q) r := by
  let Z := ((twinPrimeInterval x y).card:ℝ)
  let L := finiteLoss x y Q
  let c := angularScale y
  have hc : 0<c := by dsimp [c,angularScale]; positivity
  have hi := truncated_half_arc (div_nonneg hb hc.le) hfit hr (centers x y Q)
  have ht := intervalIntegral.integral_mono_on (μ:=volume) hb
    (f:=fun w => Z^2*(‖uniformPeak w‖^2-2*L))
    (g:=fun w => realEnergy (centers x y Q) (w/c))
    ((continuous_const.mul ((uniformPeak_continuous.norm.pow 2).sub continuous_const)).intervalIntegrable _ _)
    (((realEnergy_continuous _).comp (continuous_id.div_const c)).intervalIntegrable _ _)
    (fun w hw => finite_angular_energy_at hy hQ hn (by rw [abs_of_nonneg hw.1]; exact hw.2.trans hb4))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((uniformPeak_continuous.norm.pow 2).intervalIntegrable _ _) (intervalIntegrable_const),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_comp_div _ hc.ne'] at ht
  have hp := peakPrimitive_lower hb (by linarith : b≤16)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb] at hp
  simp only [zero_div, smul_eq_mul] at ht
  have hle : Z^2*(peakPrimitive b-2*b*L) ≤ c*(∫ u in (0:ℝ)..b/c, realEnergy (centers x y Q) u) := by
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg Z)
    linarith only [hp]
  apply le_trans _ hi
  have hle' := (div_le_iff₀ hc).mpr (by simpa only [mul_comm c] using hle)
  change Z^2/(Real.pi*(y/6)) * (peakPrimitive b-2*b*L) ≤ _
  calc
    _ = 2*(Z^2*(peakPrimitive b-2*b*L)/c) := by dsimp [c,angularScale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (by norm_num)
end TwinBrunSieve.Certificate90Fourier
