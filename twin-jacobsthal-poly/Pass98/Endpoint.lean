import Subcubic.RankinEndpointCertificate
import Subcubic.RankinEndpointLogs

namespace Subcubic.Pass98

/-- Two upward rectangular cells enclose the Rankin integral at a rational endpoint. -/
theorem endpoint {q s I E G : ℚ}
    (hq : (5756463/500000 : ℚ) ≤ q) (hq' : q ≤ 20) (hs : 0 ≤ s)
    (hI : let d := (q-115129/10000)/2
          rankinCellUpperQ (115129/10000) d 0 + rankinCellUpperQ (115129/10000) d 1 ≤ I)
    (hE : rankinExpUpperQ (q/5) ≤ E)
    (hG : -s/5*q+65528347/10000000+I+5*E/(115129/10000)^3 ≤ G) :
    rankinExplicitLogBound (65528347/10000000) s q ≤ G := by
  let a : ℚ := 115129/10000
  let d : ℚ := (q-a)/2
  have hqR : (5756463/500000 : ℝ) ≤ q := by
    have h := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at h; exact h
  have hqR' : (q:ℝ) ≤ 20 := by exact_mod_cast hq'
  have hgrid : gridPoint (a:ℝ) d 2 = q := by
    dsimp [gridPoint, d]; push_cast; ring
  have hd : (0:ℝ)<d := by
    dsimp [d,a]; push_cast; linarith only [hqR]
  have hsI : rankinCellSum a d 2 ≤ I := by
    have hcast := Rat.cast_le (K := ℝ) |>.mpr hI
    simpa [rankinCellSum, Finset.sum_range_succ, d, a] using hcast
  apply rankinLogBound_le_certificate (a := a) (δ := d) (n := 2) (l := (q:ℝ))
    (I := (I:ℝ)) (E := (E:ℝ)) (by norm_num [a]) hd (by norm_num)
    (hgrid ▸ hqR') (by norm_num [a]; linarith only [rankin_log_cutoff_lower])
    (rankin_log_cutoff_bounds.2.trans hqR) le_rfl (le_of_eq hgrid.symm)
    (by exact_mod_cast hs) hsI
  · rw [hgrid]
    have he := rankinExpUpper_le_of_rat hE
    push_cast at he; exact he
  · have h := (Rat.cast_le (K := ℝ)).mpr hG
    dsimp [a]; push_cast at h ⊢; exact h

end Subcubic.Pass98
