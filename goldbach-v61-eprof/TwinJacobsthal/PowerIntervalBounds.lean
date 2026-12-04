import TwinJacobsthal.NaturalPowerCutoffs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

theorem power_interval_increment_bound {β x : ℝ} (hβ : 1 ≤ β) (hx : 1 ≤ x) :
    (x + 1) ^ β - x ^ β ≤ (β * 2 ^ (β - 1)) * x ^ (β - 1) := by
  have hx0 : 0 < x := by linarith
  have hb0 : 0 ≤ β := by linarith
  have hb1 : 0 ≤ β - 1 := by linarith
  have ht := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := x) (b := x + 1) (f := fun y : ℝ => y ^ β)
    (f' := fun y : ℝ => β * y ^ (β - 1)) (C := β * (2 * x) ^ (β - 1))
    (fun y _ => (Real.hasDerivAt_rpow_const (Or.inr hβ)).hasDerivWithinAt)
    (by
      intro y hy
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hyp : y ^ (β - 1) ≤ (2 * x) ^ (β - 1) :=
        Real.rpow_le_rpow hy0 (by linarith [hy.2]) hb1
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb0 (Real.rpow_nonneg hy0 _))]
        using mul_le_mul_of_nonneg_left hyp hb0)
    (x + 1) (by constructor <;> linarith)
  have hinc : 0 ≤ (x + 1) ^ β - x ^ β :=
    sub_nonneg.mpr (Real.rpow_le_rpow hx0.le (by linarith) hb0)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hinc, add_sub_cancel_left, mul_one,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le, mul_assoc] using ht

def powerIntervalStart (β x : ℝ) : ℕ := ⌊x ^ β⌋₊
def powerIntervalTop (β x : ℝ) : ℕ := ⌈(x + 1) ^ β⌉₊
def powerIntervalSpan (β x : ℝ) : ℕ := powerIntervalTop β x - powerIntervalStart β x
def powerIntervalShiftedTop (β : ℝ) (h : ℕ) (x : ℝ) : ℕ := powerIntervalTop β x + 2 * h

theorem powerIntervalStart_le_top {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    powerIntervalStart β x ≤ powerIntervalTop β x := by
  apply (Nat.cast_le (α := ℝ)).mp
  exact (Nat.floor_le (Real.rpow_nonneg hx β)).trans
    ((Real.rpow_le_rpow hx (by linarith) hβ).trans (Nat.le_ceil _))

theorem powerIntervalStart_add_span {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    powerIntervalStart β x + powerIntervalSpan β x = powerIntervalTop β x := by
  exact Nat.add_sub_of_le (powerIntervalStart_le_top hβ hx)

theorem powerIntervalStart_eventually_pos {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ x : ℝ in atTop, 0 < powerIntervalStart β x := by
  filter_upwards [eventually_rpow_floor_bounds hβ] with x hx
  exact hx.1

theorem powerInterval_contains {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) {n : ℕ}
    (hn : x ^ β < (n : ℝ) ∧ (n : ℝ) < (x + 1) ^ β - 1) :
    powerIntervalStart β x ≤ n ∧ n ≤ powerIntervalStart β x + powerIntervalSpan β x := by
  rw [powerIntervalStart_add_span hβ hx]
  constructor
  · exact Nat.cast_le.mp ((Nat.floor_le (Real.rpow_nonneg hx β)).trans hn.1.le)
  · apply (Nat.cast_le (α := ℝ)).mp
    exact (show (n : ℝ) ≤ (x + 1) ^ β by linarith [hn.2]).trans (Nat.le_ceil _)

theorem powerIntervalSpan_bound {β x : ℝ} (hβ : 1 ≤ β) (hx : 1 ≤ x) :
    (powerIntervalSpan β x : ℝ) ≤ (β * 2 ^ (β - 1) + 2) * x ^ (β - 1) := by
  have hx0 : 0 ≤ x := by linarith
  have ht := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : 0 ≤ x + 1) β)
  have hs := Nat.lt_floor_add_one (x ^ β)
  have hi := power_interval_increment_bound hβ hx
  have hp : 1 ≤ x ^ (β - 1) := Real.one_le_rpow hx (by linarith)
  unfold powerIntervalSpan powerIntervalTop powerIntervalStart
  have hst : ⌊x ^ β⌋₊ ≤ ⌈(x + 1) ^ β⌉₊ := powerIntervalStart_le_top (β := β) (by linarith) hx0
  rw [Nat.cast_sub hst]
  nlinarith

theorem powerIntervalShiftedTop_bound {β x : ℝ} (hβ : 0 ≤ β) (hx : 1 ≤ x) (h : ℕ) :
    (powerIntervalShiftedTop β h x : ℝ) ≤ (2 ^ β + 1 + 2 * h) * x ^ β := by
  have hx0 : 0 ≤ x := by linarith
  have ht := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : 0 ≤ x + 1) β)
  have hp : 1 ≤ x ^ β := Real.one_le_rpow hx hβ
  have hi := Real.rpow_le_rpow (by linarith : 0 ≤ x + 1) (show x + 1 ≤ 2 * x by linarith) hβ
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0] at hi
  unfold powerIntervalShiftedTop powerIntervalTop
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h) (sub_nonneg.mpr hp)]

theorem powerIntervalSpan_isBigO {β : ℝ} (hβ : 1 ≤ β) :
    (fun x : ℝ => (powerIntervalSpan β x : ℝ)) =O[atTop] (fun x : ℝ => x ^ (β - 1)) := by
  apply IsBigO.of_bound (β * 2 ^ (β - 1) + 2)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (powerIntervalSpan β x : ℝ)),
    abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) (β - 1))] using powerIntervalSpan_bound hβ hx

theorem powerIntervalShiftedTop_isBigO {β : ℝ} (hβ : 0 ≤ β) (h : ℕ) :
    (fun x : ℝ => (powerIntervalShiftedTop β h x : ℝ)) =O[atTop] (fun x : ℝ => x ^ β) := by
  apply IsBigO.of_bound (2 ^ β + 1 + 2 * h)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (powerIntervalShiftedTop β h x : ℝ)),
    abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) β)] using powerIntervalShiftedTop_bound hβ hx h

end
end TwinJacobsthal
