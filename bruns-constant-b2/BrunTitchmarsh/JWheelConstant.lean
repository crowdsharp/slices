import BrunTitchmarsh.JAsymptotics
import BrunTitchmarsh.JPrimeDeletion
import Mathlib.Tactic.LinearCombination

/-! Exact change of the logarithmic constant under addition of a wheel prime. -/
namespace BrunTitchmarsh
open Filter Topology

theorem density_pos {M : ℕ} (hM : 0 < M) : 0 < density M := by
  rw [density_eq_totient]
  exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hM) (by exact_mod_cast hM)

noncomputable def jLogShift (M : ℕ) : ℝ := jLogConstant M / density M

theorem jLogConstant_prime_relation {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : ¬p ∣ M) :
    jLogConstant M = jLogConstant (M * p) +
      (1 / ((p : ℝ) - 1)) * jLogConstant (M * p) -
      (1 / ((p : ℝ) - 1)) * density (M * p) * Real.log p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hMp : 0 < M * p := Nat.mul_pos hM hp.pos
  have ht := tendsto_jSum_sub_log hMp
  have hscale : Tendsto (fun X : ℝ => X / (p : ℝ)) atTop atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_id : Tendsto (fun X : ℝ => X) atTop atTop).atTop_mul_const (inv_pos.mpr hp0)
  have hlim := (ht.add ((ht.comp hscale).const_mul (1 / ((p : ℝ) - 1)))).sub_const
    ((1 / ((p : ℝ) - 1)) * density (M * p) * Real.log p)
  apply jLogConstant_eq_of_tendsto hM
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  dsimp
  rw [jSum_prime_decomposition M hp hc X,
    Real.log_div (by linarith : X ≠ 0) (ne_of_gt hp0), density_delete_prime hM hp hc]
  field_simp
  ring

theorem jLogShift_delete_prime {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hc : ¬p ∣ M) :
    jLogShift (M * p) = jLogShift M + Real.log p / (p : ℝ) := by
  have hd : density M ≠ 0 := ne_of_gt (density_pos hM)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hrel := jLogConstant_prime_relation hM hp hc
  rw [density_delete_prime hM hp hc] at hrel
  unfold jLogShift
  rw [density_delete_prime hM hp hc]
  field_simp at hrel ⊢
  linear_combination - density M * hrel

theorem jLogShift_one : jLogShift 1 = jConstant 1 + Real.eulerMascheroniConstant := by
  have hd : density 1 = 1 := by norm_num [density_eq_totient]
  simp [jLogShift, jLogConstant, hd]

end BrunTitchmarsh
