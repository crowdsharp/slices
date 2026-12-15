import ExplicitMertensDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace ExplicitMertensDag.ExpPerturbationProductAdapter
open ExplicitMertensDag.Specs

private theorem exp_deviation {e : ℝ} (he : |e| ≤ 1 / 2) :
    |Real.exp e - 1| ≤ 2 * |e| := by
  let x := |e|
  have hx : 0 ≤ x := abs_nonneg _
  have hhalf : x ≤ 1 / 2 := he
  have hprod : (1 - x) * Real.exp x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith only [h]
  have hupper : Real.exp x ≤ 1 + 2 * x := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1 - x by linarith)).1
    have hbound : 1 ≤ (1 - x) * (1 + 2 * x) := by
      nlinarith only [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
    exact hprod.trans hbound
  apply abs_le.2
  constructor
  · have h := Real.add_one_le_exp e
    have hneg : -x ≤ e := neg_abs_le e
    linarith only [hx, h, hneg]
  · have h := (Real.exp_le_exp.mpr (le_abs_self e)).trans hupper
    linarith only [h]

theorem exp_perturbation_product_ok : ExpPerturbationToProductBoundAdapterSpec := by
  intro N P hN hP h
  let L := Real.log (N : ℝ)
  let γ := Real.eulerMascheroniConstant
  let e := Real.log P + γ + Real.log L
  have hcast : (300 : ℝ) ≤ N := by exact_mod_cast hN
  have hexpN : Real.exp 1 ≤ (N : ℝ) :=
    (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 300)).trans hcast
  have hL : 1 ≤ L := by
    have hl := Real.log_le_log (Real.exp_pos 1) hexpN
    simpa only [Real.log_exp] using hl
  have hLpos : 0 < L := by linarith
  have hden : (0 : ℝ) < 2 * L := by linarith
  have hδ : |e| ≤ 1 / (2 * L) := h
  have hδ' : |e| ≤ 1 / 2 := hδ.trans ((div_le_iff₀ hden).2 (by linarith))
  have hcancel : Real.exp (-γ) * Real.exp γ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heq : P = (Real.exp (-γ) / L) * Real.exp e := by
    dsimp only [e]
    rw [Real.exp_add, Real.exp_add, Real.exp_log hP, Real.exp_log hLpos]
    calc
      _ = P * 1 := (mul_one P).symm
      _ = P * (Real.exp (-γ) * Real.exp γ) := by rw [hcancel]
      _ = _ := by field_simp <;> ring
  have hγ : 0 ≤ γ := by
    have h := Real.one_half_lt_eulerMascheroniConstant
    dsimp [γ]
    linarith
  have hbase : Real.exp (-γ) / L ≤ 1 / L :=
    div_le_div_of_nonneg_right (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)) hLpos.le
  have hbasePos : 0 ≤ Real.exp (-γ) / L := div_nonneg (Real.exp_nonneg _) hLpos.le
  change |P - Real.exp (-γ) / L| ≤ 1 / L ^ 2
  calc
    _ = (Real.exp (-γ) / L) * |Real.exp e - 1| := by
      rw [heq, ← mul_sub_one, abs_mul, abs_of_nonneg hbasePos]
    _ ≤ (1 / L) * (2 * |e|) :=
      mul_le_mul hbase (exp_deviation hδ') (abs_nonneg _) (div_nonneg zero_le_one hLpos.le)
    _ ≤ (1 / L) * (2 * (1 / (2 * L))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ (by norm_num))
        (div_nonneg zero_le_one hLpos.le)
    _ = _ := by field_simp <;> ring
#print axioms exp_perturbation_product_ok
end ExplicitMertensDag.ExpPerturbationProductAdapter
