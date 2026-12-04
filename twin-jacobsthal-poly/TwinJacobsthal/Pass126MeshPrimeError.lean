import TwinJacobsthal.Pass126PrimeBins
import TwinJacobsthal.Pass101VTail

/-! An unconditional reciprocal-prime error in the stored mesh's units.
The numerical mesh uses 8e9/1e15 = 8e-6.  The present Mertens estimate
certifies that allowance at a larger height than the manuscript's 6000. -/
namespace TwinJacobsthal.Pass126
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2500000

theorem reciprocal_error_after {L z : ℝ} (hL : 100 ≤ L) (hz : Real.exp L + 1 ≤ z) :
    |2 * Pass100Replay.primeReciprocalError z| ≤ (208 / 125) / L := by
  have hex := Real.sum_le_exp_of_nonneg (x := (100 : ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hex
  have he := Real.exp_le_exp.mpr hL
  have hbig : 400000 ≤ z := by linarith
  have hl : L ≤ Real.log (z - 1) := by
    have h := Real.log_le_log (Real.exp_pos L) (show Real.exp L ≤ z - 1 by linarith)
    simpa using h
  have hb := (Pass101.reciprocal_error hbig).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith : (0 : ℝ) < L) hl)
  rw [abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)
  convert hh using 1 <;> ring

theorem stored_allowance_after {z : ℝ} (hz : Real.exp 208000 + 1 ≤ z) :
    |2 * primeReciprocalSum z - 2 * Real.log (Real.log z) -
      2 * Pass100Replay.primeReciprocalSeriesConstant| ≤ 1 / 125000 := by
  have h := reciprocal_error_after (by norm_num : (100 : ℝ) ≤ 208000) hz
  norm_num at h
  convert h using 1
  unfold Pass100Replay.primeReciprocalError
  congr 1
  ring

def meshCut (z : ℝ) (i j : ℕ) : ℝ := z ^ ((i : ℝ) / (j : ℝ))

theorem meshCut_pos {z : ℝ} (hz : 0 < z) (i j : ℕ) : 0 < meshCut z i j :=
  Real.rpow_pos_of_pos hz _

theorem meshCut_antitone {z : ℝ} (hz : 1 ≤ z) (i : ℕ) {a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) : meshCut z i b ≤ meshCut z i a := by
  apply Real.rpow_le_rpow_of_exponent_le hz
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast ha)
    (by exact_mod_cast hab)

theorem meshCut_loglog {z : ℝ} (hz : 1 < z) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    Real.log (Real.log (meshCut z i j)) =
      Real.log ((i : ℝ) * Real.log z) - Real.log (j : ℝ) := by
  rw [meshCut, Real.log_rpow (by linarith : (0 : ℝ) < z), div_mul_eq_mul_div,
    Real.log_div (mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hi)) (Real.log_pos hz).ne')
      (by exact_mod_cast (Nat.ne_of_gt hj))]

theorem meshCut_log_step {z : ℝ} (hz : 1 < z) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    2 * (Real.log (Real.log (meshCut z i j)) - Real.log (Real.log (meshCut z i (j + 1)))) =
      2 * Real.log (1 + 1 / (j : ℝ)) := by
  rw [meshCut_loglog hz hi hj, meshCut_loglog hz hi (by omega)]
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have he : 1 + 1 / (j : ℝ) = ((j : ℝ) + 1) / (j : ℝ) := by field_simp
  rw [he, Real.log_div (by positivity) hjr.ne']
  push_cast
  ring

theorem meshCut_large {z : ℝ} (hz : 1 < z) (hlog : 3328016 ≤ Real.log z)
    {i j : ℕ} (hi : 2048 ≤ i) (hj : 0 < j) (hju : j ≤ 32768) :
    Real.exp 208000 + 1 ≤ meshCut z i j := by
  have hir : (2048 : ℝ) ≤ i := by exact_mod_cast hi
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hjur : (j : ℝ) ≤ 32768 := by exact_mod_cast hju
  have hp : 208001 ≤ (i : ℝ) / (j : ℝ) * Real.log z := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hjr).mpr
    have hm := mul_le_mul_of_nonneg_right hir (Real.log_pos hz).le
    nlinarith only [hm, hlog, hjur]
  have hc : Real.exp 208001 ≤ meshCut z i j := by
    have hh := Real.exp_le_exp.mpr hp
    simpa only [meshCut, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < z),
      mul_comm (Real.log z)] using hh
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 : ℝ)) (Real.exp_pos 208000).le
  rw [← Real.exp_add] at he
  norm_num at he
  have hbase := Real.add_one_le_exp (208000 : ℝ)
  linarith

theorem meshCut_stored_error {z : ℝ} (hz : 1 < z) (hlog : 3328016 ≤ Real.log z)
    {i j : ℕ} (hi : 2048 ≤ i) (hj : 0 < j) (hju : j ≤ 32768) :
    |2 * primeReciprocalSum (meshCut z i j) -
      2 * Real.log (Real.log (meshCut z i j)) -
      2 * Pass100Replay.primeReciprocalSeriesConstant| ≤ 1 / 125000 :=
  stored_allowance_after (meshCut_large hz hlog hi hj hju)

end
end TwinJacobsthal.Pass126
