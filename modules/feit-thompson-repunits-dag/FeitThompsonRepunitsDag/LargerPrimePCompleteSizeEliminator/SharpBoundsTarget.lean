import FeitThompsonRepunitsDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

open scoped Classical

namespace FeitThompsonRepunitsDag.LargerPrimePCompleteSizeEliminator

private theorem power_step (a q : ℕ) (hq : 3 ≤ q) (hqa : q ≤ a) :
    (a+1)^q < q*a^q := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hqa' : (q : ℝ) ≤ a := by exact_mod_cast hqa
  have harg : (q : ℝ) * (1 / (a : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one ha']
    exact hqa'
  have hbase : (0 : ℝ) ≤ 1 + 1 / (a : ℝ) := by positivity
  have he : (1 + 1 / (a : ℝ)) ^ q < (q : ℝ) := calc
    _ ≤ (Real.exp (1 / (a : ℝ))) ^ q :=
      pow_le_pow_left₀ hbase (by simpa [add_comm] using Real.add_one_le_exp (1 / (a : ℝ))) _
    _ = Real.exp ((q : ℝ) * (1 / (a : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr harg
    _ < (q : ℝ) := Real.exp_one_lt_d9.trans_le (show (2.7182818286 : ℝ) ≤ q from
      (by norm_num : (2.7182818286 : ℝ) ≤ 3).trans (by exact_mod_cast hq))
  have hmul := mul_lt_mul_of_pos_right he (pow_pos ha' q)
  rw [← mul_pow, add_mul, one_mul, one_div_mul_cancel ha'.ne'] at hmul
  exact_mod_cast hmul

private theorem power_bound (q p : ℕ) (hq : 3 ≤ q) (hp : q < p) :
    p^q < (p-1)*q^(p-1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ p by omega)
  induction d with
  | zero =>
      simp only [Nat.add_zero, Nat.add_sub_cancel]
      exact power_step q q hq le_rfl
  | succ d ih =>
      have h := ih (by omega)
      let a := q+1+d
      change (a+1)^q < (a+1-1)*q^(a+1-1)
      rw [Nat.add_sub_cancel]
      change a^q < (a-1)*q^(a-1) at h
      calc
        _ < q*a^q := power_step a q hq (by dsimp [a]; omega)
        _ < q*((a-1)*q^(a-1)) := Nat.mul_lt_mul_of_pos_left h (by omega)
        _ = (a-1)*q^a := by
          rw [show a = (a-1)+1 by dsimp [a]; omega]
          rw [show a-1+1-1 = a-1 by omega, pow_succ]
          ac_rfl
        _ ≤ a*q^a := Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem larger_prime_p_size_ft_ok : FeitThompsonRepunitsDag.Specs.LargerPrimePCompleteSizeEliminatorSpec := by
  intro p q hq hp
  have hp₀ : 0 < p-1 := by omega
  have hq₀ : 0 < q-1 := by omega
  have hpow₀ : p ≤ p^q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ q by omega)
  have hpos : 0 < (p^q-1)/(p-1) := by
    apply Nat.succ_le_of_lt
    exact (Nat.le_div_iff_mul_le hp₀).mpr (by omega)
  have hhi : (p^q-1)/(p-1) < q^(p-1) := by
    apply (Nat.div_lt_iff_lt_mul hp₀).mpr
    rw [Nat.mul_comm]
    exact (Nat.sub_le _ _).trans_lt (power_bound q p hq hp)
  have hlo : q^(p-1) ≤ (q^p-1)/(q-1) := by
    apply (Nat.le_div_iff_mul_le hq₀).mpr
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_succ, show p-1+1=p by omega]
    have hqpow : 0 < q^(p-1) := Nat.pow_pos (by omega)
    omega
  have hlt := hhi.trans_le hlo
  exact ⟨hpos,hlt,fun hd => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)⟩

end FeitThompsonRepunitsDag.LargerPrimePCompleteSizeEliminator
