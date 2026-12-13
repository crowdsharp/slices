import BanachNewtonRatesDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace BanachNewtonRatesDag.NewtonQuadraticConvergenceWitness


theorem newton_quad_rate_ok : BanachNewtonRatesDag.Specs.NewtonQuadraticConvergenceWitnessSpec := by
  intro M m xstar f df x hM hm hroot htaylor hstep k
  let C := M / (2 * m)
  have hC : 0 ≤ C := div_nonneg hM.le (mul_nonneg (by norm_num) hm.le)
  have step (j : ℕ) :
      C * |x (j + 1) - xstar| ≤ (C * |x j - xstar|) ^ 2 := by
    obtain ⟨hdf, hr⟩ := htaylor (x j)
    rw [hroot, sub_zero] at hr
    have hp : 0 < |df (x j)| := hm.trans_le hdf
    have hn : df (x j) ≠ 0 := abs_pos.mp hp
    have he : x (j + 1) - xstar =
        -(f (x j) - df (x j) * (x j - xstar)) / df (x j) := by
      rw [hstep]
      field_simp [hn] <;> ring
    rw [he, abs_div, abs_neg]
    calc
      _ ≤ C * (((M / 2) * (x j - xstar) ^ 2) / |df (x j)|) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hp.le) hC
      _ ≤ C * (((M / 2) * (x j - xstar) ^ 2) / m) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _)) hm hdf) hC
      _ = _ := by
        rw [mul_pow, sq_abs]
        dsimp only [C]
        ring
  change C * |x k - xstar| ≤ (C * |x 0 - xstar|) ^ (2 ^ k)
  induction k with
  | zero => simp
  | succ k ih =>
    exact (step k).trans (by
      rw [pow_succ (2 : ℕ), pow_mul]
      exact pow_le_pow_left₀ (mul_nonneg hC (abs_nonneg _)) ih 2)

end BanachNewtonRatesDag.NewtonQuadraticConvergenceWitness
