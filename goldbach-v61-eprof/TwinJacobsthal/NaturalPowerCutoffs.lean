import TwinJacobsthal.SquarefreeCountingScale

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

theorem nat_floor_half_bounds {y : ℝ} (hy : 2 ≤ y) :
    0 < ⌊y⌋₊ ∧ y / 2 ≤ (⌊y⌋₊ : ℝ) ∧ (⌊y⌋₊ : ℝ) ≤ y := by
  have hp : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr (by linarith)
  have hl := Nat.lt_floor_add_one y
  exact ⟨hp, by linarith, Nat.floor_le (by linarith)⟩

theorem nat_ceil_double_bounds {y : ℝ} (hy : 1 ≤ y) :
    0 < ⌈y⌉₊ ∧ y ≤ (⌈y⌉₊ : ℝ) ∧ (⌈y⌉₊ : ℝ) ≤ 2 * y := by
  have hu := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
  exact ⟨Nat.ceil_pos.mpr (by linarith), Nat.le_ceil y, by linarith⟩

theorem nat_floor_inv_bound {y : ℝ} (hy : 2 ≤ y) : 1 / (⌊y⌋₊ : ℝ) ≤ 2 / y := by
  have hf := nat_floor_half_bounds hy
  have h := one_div_le_one_div_of_le (by linarith : 0 < y / 2) hf.2.1
  simpa only [one_div_div, div_mul_eq_mul_div, one_mul] using h

theorem nat_ceil_inv_bound {y : ℝ} (hy : 0 < y) : 1 / (⌈y⌉₊ : ℝ) ≤ 1 / y :=
  one_div_le_one_div_of_le hy (Nat.le_ceil y)

theorem eventually_rpow_floor_bounds {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, 0 < ⌊x ^ γ⌋₊ ∧ x ^ γ / 2 ≤ (⌊x ^ γ⌋₊ : ℝ) ∧
      (⌊x ^ γ⌋₊ : ℝ) ≤ x ^ γ := by
  filter_upwards [(tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop (2 : ℝ))]
    with x hx
  exact nat_floor_half_bounds hx

theorem eventually_rpow_ceil_bounds {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, 0 < ⌈x ^ γ⌉₊ ∧ x ^ γ ≤ (⌈x ^ γ⌉₊ : ℝ) ∧
      (⌈x ^ γ⌉₊ : ℝ) ≤ 2 * x ^ γ := by
  filter_upwards [(tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop (1 : ℝ))]
    with x hx
  exact nat_ceil_double_bounds hx

theorem nat_floor_rpow_inv_isBigO {γ : ℝ} (hγ : 0 < γ) :
    (fun x : ℝ => 1 / (⌊x ^ γ⌋₊ : ℝ)) =O[atTop] (fun x : ℝ => x ^ (-γ)) := by
  apply IsBigO.of_bound 2
  filter_upwards [(tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hb := nat_floor_inv_bound hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (⌊x ^ γ⌋₊ : ℝ)),
    abs_of_pos (Real.rpow_pos_of_pos hx0 (-γ)), Real.rpow_neg hx0.le]
  simpa only [div_eq_mul_inv, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hx0 γ).le)] using hb

theorem nat_ceil_rpow_inv_isBigO (γ : ℝ) :
    (fun x : ℝ => 1 / (⌈x ^ γ⌉₊ : ℝ)) =O[atTop] (fun x : ℝ => x ^ (-γ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hb := nat_ceil_inv_bound (Real.rpow_pos_of_pos hx γ)
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (⌈x ^ γ⌉₊ : ℝ)),
    abs_of_pos (Real.rpow_pos_of_pos hx (-γ)), one_mul, Real.rpow_neg hx.le]
  simpa only [one_div, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hx γ).le)] using hb

theorem nat_ceil_rpow_isBigO {γ : ℝ} (hγ : 0 < γ) :
    (fun x : ℝ => (⌈x ^ γ⌉₊ : ℝ)) =O[atTop] (fun x : ℝ => x ^ γ) := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_rpow_ceil_bounds hγ, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (⌈x ^ γ⌉₊ : ℝ)),
    abs_of_pos (Real.rpow_pos_of_pos hx0 γ)] using hx.2.2

end
end TwinJacobsthal
