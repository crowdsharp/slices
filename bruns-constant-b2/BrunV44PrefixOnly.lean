import BrunV44NineRungs
import AllScaleExports114

open Set MeasureTheory Real Filter Topology
namespace TwinBrunSieve.MasterCoordinator
open Certificate77 Certificate91 Certificate114Brun
open private logModel scale_count from BrunV44NineRungs

set_option maxHeartbeats 1500000

private noncomputable abbrev width : ℝ := 10^18 / 2
private noncomputable abbrev finish : ℝ := 16*width

/-- Reciprocal weight on a disjoint interval uses the lower member of each pair. -/
theorem prefix_increment {a y : ℝ} (ha : 0<a) (hy : 0≤y) :
    brunPrefix (a+y) - brunPrefix a ≤ (2/a)*((twinPrimeCount (a+y):ℝ) - (twinPrimeCount a:ℝ)) := by
  classical
  have hsub : twinPrimeInterval 0 a ⊆ twinPrimeInterval 0 (a+y) := by
    intro p hp
    rcases mem_twinPrimeInterval.mp hp with ⟨h₁,h₂,h₃,h₄⟩
    exact mem_twinPrimeInterval.mpr ⟨h₁,h₂,h₃,by linarith⟩
  have hsum := Finset.sum_sdiff hsub (f:=fun p : ℕ => 1/(p:ℝ) + 1/((p:ℝ)+2))
  rw [← twinPrimeInterval_eq_sdiff ha.le] at hsum
  have hcard := twinPrimeCount_difference ha.le hy
  have hmono : twinPrimeCount a ≤ twinPrimeCount (a+y) := Finset.card_le_card hsub
  have hcast : ((twinPrimeCount (a+y):ℝ) - (twinPrimeCount a:ℝ)) = ((twinPrimeInterval a y).card:ℝ) := by
    rw [← Nat.cast_sub hmono,hcard]
  rw [hcast,mul_comm]
  unfold brunPrefix
  rw [← hsum,add_sub_cancel_right]
  calc
    _ ≤ ∑ p ∈ twinPrimeInterval a y, (2/a) := by
      apply Finset.sum_le_sum
      intro p hp
      have hl := (mem_twinPrimeInterval.mp hp).2.2.1
      have h₁ := one_div_le_one_div_of_le ha hl.le
      have h₂ := one_div_le_one_div_of_le ha (show a ≤ (p:ℝ)+2 by linarith)
      exact (add_le_add h₁ h₂).trans_eq (by ring)
    _ = _ := by simp

private theorem block_count {a : ℝ} (ha : 3*10^18 ≤ a) :
    ((twinPrimeCount (a+width):ℝ) - (twinPrimeCount a:ℝ)) ≤ 2600000000000000 := by
  have hw : 0 < width := by norm_num [width]
  have hr := Real.sq_sqrt hw.le
  have hs : Real.sqrt width ≤ 10^9 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [hr]
    norm_num [width]
  have h := Certificate114Counts.v44_clean_interval_sqrt
    (by norm_num [width] : 500000000000 ≤ width)
    (show (40875/100000)*Real.sqrt width ≤ a by
      calc
        _ ≤ (40875/100000:ℝ)*10^9 := mul_le_mul_of_nonneg_left hs (by norm_num)
        _ ≤ 3*10^18 := by norm_num
        _ ≤ a := ha)
  have hm : twinPrimeCount a ≤ twinPrimeCount (a+width) :=
    Certificate53.twinPrimeCount_mono (by linarith only [hw])
  rw [Nat.cast_sub hm] at h
  have hl : 407/10 ≤ Real.log width := by
    rw [show width = (10:ℝ)^18/2 from rfl,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    push_cast
    linarith only [Certificate114Counts.log_ten_enclosure.1,Real.log_two_lt_d9]
  have h8 : width^(-(1/8:ℝ)) ≤ 1/160 := Certificate114AllScale.negative_power_of_root_lower
    hw (by norm_num) (n:=8) (by decide) (by norm_num [width])
  have h2 : width^(-(1/2:ℝ)) ≤ 1/100000000 := Certificate114AllScale.negative_power_of_root_lower
    hw (by norm_num) (n:=2) (by decide) (by norm_num [width])
  have hmin := (min_le_left ((1628458/1000)*width^(-(1/8:ℝ))) ((4920007/100)*width^(-(1/5:ℝ)))).trans
    (mul_le_mul_of_nonneg_left h8 (by norm_num))
  have hd : 2032 ≤ Certificate114Counts.v44Denominator width := by
    unfold Certificate114Counts.v44Denominator
    have hlog := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤407/10) hl 2
    linarith only [hmin,h2,hl,hlog]
  apply h.le.trans ((div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)).mpr ?_)
  calc
    _ ≤ 8*(132032366/10^8)*width := by
      have hc := Certificate89.manuscript_constant_interval.2.le
      gcongr
    _ ≤ 2600000000000000*(2032:ℝ) := by norm_num [width]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by norm_num)

private noncomputable def correctedPrefix (t : ℝ) := brunPrefix t - (2/finish)*(twinPrimeCount t:ℝ)

private theorem pointwise_le_model {t : ℝ} (ht : x0 ≤ t) : countDensity t ≤ logModel t := by
  have hp := lt_of_lt_of_le (by norm_num [x0] : 0<x0) ht
  have hc := v44_pointwise_pure_log_form (show 4000000000000000000 ≤ t from ht)
  exact (mul_le_mul_of_nonneg_left hc.le (show 0 ≤ 2/t^2 by positivity)).trans_eq
    (scale_count _ _ hp)

end TwinBrunSieve.MasterCoordinator
