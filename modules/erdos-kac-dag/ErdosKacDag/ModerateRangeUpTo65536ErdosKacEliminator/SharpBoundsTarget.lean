import ErdosKacDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace ErdosKacDag.ModerateRangeUpTo65536ErdosKacEliminator


theorem moderate_65536_erdos_kac_ok : ErdosKacDag.Specs.ModerateRangeUpTo65536ErdosKacEliminatorSpec := by
  classical
  intro gaussian N z hN hNmax
  have hlow : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hhi : (N : ℝ) ≤ 65536 := by exact_mod_cast hNmax
  have hpos : 0 < (N : ℝ) := by linarith
  have hf0 : 0 ≤ Specs.erdosKacEmpCdf N z := by
    unfold Specs.erdosKacEmpCdf
    exact div_nonneg (Nat.cast_nonneg _) hpos.le
  have hf1 : Specs.erdosKacEmpCdf N z ≤ 1 := by
    unfold Specs.erdosKacEmpCdf
    apply (div_le_iff₀ hpos).2
    rw [one_mul]
    exact_mod_cast (Finset.card_filter_le _ _).trans (Nat.card_Icc 1 N).le
  have hl2low : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hl2high : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    norm_num at h
    exact h
  have hlNlow : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hlow
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
    linarith
  have hlNhigh : Real.log (N : ℝ) ≤ 16 := by
    have h := Real.log_le_log hpos hhi
    rw [show (65536 : ℝ) = 2 ^ (16 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
    linarith
  have hll : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
  have hsqrt : Real.sqrt (Real.log (Real.log (N : ℝ))) ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by norm_num, ?_⟩
    have h := Real.log_le_log (by linarith : 0 < Real.log (N : ℝ)) hlNhigh
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
    linarith
  obtain ⟨hg0, hg1⟩ := gaussian z
  have hd : |Specs.erdosKacEmpCdf N z - Specs.stdNormalHalfLineCdf z| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact hd.trans ((le_div_iff₀ (Real.sqrt_pos.2 hll)).2 (by simpa using hsqrt))

end ErdosKacDag.ModerateRangeUpTo65536ErdosKacEliminator
