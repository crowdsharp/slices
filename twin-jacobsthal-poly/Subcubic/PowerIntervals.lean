import Oppermann.PowerCertificates
import Oppermann.Bridge
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.MeanInequalitiesPow

/-! Continuous power intervals and the exponent-transfer argument (Lemma 2.1).
No analytic sieve or computational prime-gap hypothesis is used here. -/
namespace Subcubic

/-- The paper's open interval, with its essential subtraction of one. -/
def InPowerInterval (β x a : ℝ) : Prop := x ^ β < a ∧ a < (x+1)^β-1

def OddSquarefreeAlmostPrime (k a : ℕ) : Prop :=
  Odd a ∧ Squarefree a ∧ Oppermann.omega a ≤ k

/-- The exponent-transfer statement is valid for any predicate on integers. -/
def EveryPowerInterval (β : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ x : ℝ, 1 ≤ x → ∃ a : ℕ, InPowerInterval β x a ∧ P a

theorem power_add_one_le {x γ : ℝ} (hx : 0 ≤ x) (hγ : 1 ≤ γ) :
    x^γ+1 ≤ (x+1)^γ := by
  have h := NNReal.add_rpow_le_rpow_add (⟨x,hx⟩ : NNReal) 1 hγ
  simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_rpow,
    NNReal.coe_mk, NNReal.coe_one, Real.one_rpow] using h

theorem power_add_one_lt {x γ : ℝ} (hx : 1 ≤ x) (hγ : 1 < γ) :
    x^γ+1 < (x+1)^γ := by
  have hxpos : 0 < x := by linarith
  have hb := one_add_mul_self_lt_rpow_one_add
    (by linarith [inv_pos.mpr hxpos] : (-1 : ℝ) ≤ x⁻¹) (inv_ne_zero hxpos.ne') hγ
  have hm := mul_lt_mul_of_pos_left hb (Real.rpow_pos_of_pos hxpos γ)
  rw [← Real.mul_rpow hxpos.le (by positivity : 0 ≤ 1+x⁻¹),
    show x*(1+x⁻¹) = x+1 by field_simp] at hm
  have he : x^γ*x⁻¹ = x^(γ-1) := by
    rw [Real.rpow_sub hxpos, Real.rpow_one, div_eq_mul_inv]
  have hpow : 1 ≤ x^(γ-1) := Real.one_le_rpow hx (by linarith)
  have hprod : 1 < γ*x^(γ-1) := by nlinarith
  have hid : x^γ*(1+γ*x⁻¹) = x^γ+γ*x^(γ-1) := by
    rw [← he]
    ring
  rw [hid] at hm
  linarith

theorem rescaled_power_eq {x β₀ β : ℝ} (hx : 0 ≤ x) (hβ₀ : 0 < β₀) :
    (x^(β/β₀))^β₀ = x^β := by
  rw [← Real.rpow_mul hx, div_mul_cancel₀ _ hβ₀.ne']

theorem rescaled_base_one_le {x β₀ β : ℝ} (hx : 1 ≤ x)
    (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) : 1 ≤ x^(β/β₀) := by
  exact Real.one_le_rpow hx (div_nonneg (hβ₀.le.trans hβ) hβ₀.le)

theorem reverse_minkowski_upper {x β₀ β : ℝ} (hx : 1 ≤ x)
    (hβ₀ : 1 ≤ β₀) (hβ : β₀ ≤ β) :
    (x^(β/β₀)+1)^β₀ ≤ (x+1)^β := by
  have hβ₀pos : 0 < β₀ := by linarith
  have hγ : 1 ≤ β/β₀ := (le_div_iff₀ hβ₀pos).mpr (by simpa using hβ)
  have h := Real.rpow_le_rpow
    (by positivity : 0 ≤ x^(β/β₀)+1) (power_add_one_le (by linarith) hγ) hβ₀pos.le
  simpa only [← Real.rpow_mul (by linarith : 0 ≤ x+1), div_mul_cancel₀ _ hβ₀pos.ne'] using h

theorem reverse_minkowski_upper_strict {x β₀ β : ℝ} (hx : 1 ≤ x)
    (hβ₀ : 1 ≤ β₀) (hβ : β₀ < β) :
    (x^(β/β₀)+1)^β₀ < (x+1)^β := by
  have hβ₀pos : 0 < β₀ := by linarith
  have hγ : 1 < β/β₀ := (lt_div_iff₀ hβ₀pos).mpr (by simpa using hβ)
  have h := Real.rpow_lt_rpow
    (by positivity : 0 ≤ x^(β/β₀)+1) (power_add_one_lt hx hγ) hβ₀pos
  simpa only [← Real.rpow_mul (by linarith : 0 ≤ x+1), div_mul_cancel₀ _ hβ₀pos.ne'] using h

theorem reverse_minkowski_inclusion {x β₀ β a : ℝ} (hx : 1 ≤ x)
    (hβ₀ : 1 ≤ β₀) (hβ : β₀ ≤ β) (ha : InPowerInterval β₀ (x^(β/β₀)) a) :
    InPowerInterval β x a := by
  have hβ₀pos : 0 < β₀ := by linarith
  obtain ⟨hal,hau⟩ := ha
  rw [rescaled_power_eq (by linarith) hβ₀pos] at hal
  exact ⟨hal, hau.trans_le (sub_le_sub_right (reverse_minkowski_upper hx hβ₀ hβ) 1)⟩

theorem every_power_interval_exponent_mono {P : ℕ → Prop} {β₀ β : ℝ}
    (hβ₀ : 1 ≤ β₀) (hβ : β₀ ≤ β) (hbase : EveryPowerInterval β₀ P) :
    EveryPowerInterval β P := by
  intro x hx
  obtain ⟨a,ha,hP⟩ := hbase (x^(β/β₀))
    (rescaled_base_one_le hx (by linarith) hβ)
  exact ⟨a, reverse_minkowski_inclusion hx hβ₀ hβ ha, hP⟩

/-- Integer-power certificates can prove the upper endpoint without logarithms. -/
theorem fractional_power_lt_of_power_lt {v p : ℝ} {m n : ℕ}
    (hv : 0 ≤ v) (hp : 0 ≤ p) (hn : 0 < n) (hc : v^m < p^n) :
    v^((m : ℝ)/n) < p := by
  rw [← Oppermann.rpow_fraction_nat_power hv hn] at hc
  exact lt_of_pow_lt_pow_left₀ n hp hc

theorem lt_fractional_power_of_power_lt {u p : ℝ} {m n : ℕ}
    (hu : 0 ≤ u) (hn : 0 < n) (hc : p^n < u^m) :
    p < u^((m : ℝ)/n) := by
  rw [← Oppermann.rpow_fraction_nat_power hu hn] at hc
  exact lt_of_pow_lt_pow_left₀ n (Real.rpow_nonneg hu _) hc

/-- A rational micro-bridge is proved for every real x in its closed cell. -/
theorem micro_bridge_cell {u v p x : ℝ} {m n : ℕ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hn : 0 < n) (hux : u ≤ x) (hxv : x ≤ v)
    (hleft : v^m < p^n) (hright : (p+1)^n < (u+1)^m) :
    InPowerInterval ((m : ℝ)/n) x p := by
  have hx : 0 ≤ x := hu.trans hux
  have hv : 0 ≤ v := hx.trans hxv
  have he : 0 ≤ (m : ℝ)/n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hl := fractional_power_lt_of_power_lt hv hp hn hleft
  have hr := lt_fractional_power_of_power_lt (by linarith : 0 ≤ u+1) hn hright
  constructor
  · exact (Real.rpow_le_rpow hx hxv he).trans_lt hl
  · have hh := Real.rpow_le_rpow (by linarith : 0 ≤ u+1) (by linarith : u+1 ≤ x+1) he
    linarith

end Subcubic
