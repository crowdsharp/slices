import Pass90H6Head
import Pass90H6Replay
import Pass90H6Tail
import Pass90Prop32

namespace TwinBrunSieve.Certificate90H6
open Certificate76
theorem partial_enclosure :
    (284660778718:ℝ)/10^9 ≤ h6PartialProduct 326108 ∧
    h6PartialProduct 326108 ≤ (284660808718:ℝ)/10^9 := by
  have h := blocks_sound head326108 (by decide) initial
  norm_num [Encloses,scale] at h
  constructor <;> linarith only [h.1,h.2]

theorem manuscript_mass_enclosure :
    (28466:ℝ)/100 < kernelAbsoluteMass (2/5) ∧ kernelAbsoluteMass (2/5) < (33319:ℝ)/100 := by
  constructor
  · exact (by linarith only [partial_enclosure.1] : (28466:ℝ)/100 < h6PartialProduct 326108).trans_le (partial_le_full _)
  · have h := kernelAbsoluteMass_two_fifths_le_head_exp_primeTail 326108
    exact h.trans_lt ((mul_le_mul partial_enclosure.2 exponential_tail_bound (Real.exp_pos _).le (by norm_num)).trans_lt (by norm_num))

theorem uniform_decay {u : ℝ} (hu : 0<u) : |actualSieveError u| ≤ 350*u^(-(2/5:ℝ)) := by
  apply (actual_remainder hu).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu.le _)
  dsimp [remainderFactor]
  linarith only [manuscript_mass_enclosure.2]
end TwinBrunSieve.Certificate90H6
