import BrunTitchmarsh.Wheel210

/-! The finite divisor check used by Lemma 3.3 and Theorem 1.3.
We verify divisors of 210 directly; no general discrepancy monotonicity is assumed.
-/
namespace BrunTitchmarsh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem wheel_divisor_certificate : ∀ Q : Fin 211, 2 ≤ Q.val → Q.val ∣ 210 →
    0 < mass Q.val ∧ ∀ r : Fin Q.val,
      35 * (mass Q.val - scaledError Q.val r) ≤ 53 * (Q.val : ℤ) ∧
      35 * scaledError Q.val r ≤ 53 * (Q.val : ℤ) := by decide

theorem realError_divisor_bounds {Q : ℕ} (hQ : 2 ≤ Q) (hdiv : Q ∣ 210)
    {X : ℝ} (hX : 0 ≤ X) :
    -(53 : ℝ) / 35 < realError Q X ∧ realError Q X ≤ (53 : ℝ) / 35 := by
  have hle : Q ≤ 210 := Nat.le_of_dvd (by norm_num) hdiv
  obtain ⟨hm, hc⟩ := wheel_divisor_certificate ⟨Q, by omega⟩ hQ hdiv
  have hpos : 0 < Q := by omega
  have hb := hc ⟨⌊X⌋₊ % Q, Nat.mod_lt _ hpos⟩
  simp only [scaledError_mod] at hb
  have hlo : 35 * ((mass Q : ℝ) - (scaledError Q ⌊X⌋₊ : ℝ)) ≤ 53 * (Q : ℝ) := by
    exact_mod_cast hb.1
  have hhi : 35 * (scaledError Q ⌊X⌋₊ : ℝ) ≤ 53 * (Q : ℝ) := by exact_mod_cast hb.2
  have hm' : (0 : ℝ) < (mass Q : ℝ) := by exact_mod_cast hm
  have hq : (0 : ℝ) < Q := by positivity
  have ht0 : 0 ≤ X - (⌊X⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hX)
  have ht1 : X - (⌊X⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one X]
  have hs := realError_scaled Q hpos X
  have hlower : -(53 : ℝ) * Q < 35 * ((Q : ℝ) * realError Q X) := by nlinarith
  have hupper : 35 * ((Q : ℝ) * realError Q X) ≤ 53 * (Q : ℝ) := by nlinarith
  constructor <;> nlinarith

theorem interval_discrepancy_divisor_210 {Q : ℕ} (hQ : 0 < Q) (hdiv : Q ∣ 210)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |intervalError Q α β| < (106 : ℝ) / 35 := by
  by_cases he : Q = 1
  · subst Q
    have hc : ∀ X : ℝ, realCount 1 X = (⌊X⌋₊ : ℝ) := by
      intro X
      simp [realCount, prefixCount, unitIndicator]
    have hd : density 1 = 1 := by norm_num [density, mass, prefixCount, unitIndicator]
    have ha := Nat.floor_le hα
    have hb := Nat.floor_le hβ
    have ha' := Nat.lt_floor_add_one α
    have hb' := Nat.lt_floor_add_one β
    simp only [intervalError, hc, hd, one_mul, abs_lt]
    constructor <;> linarith
  · have ha := realError_divisor_bounds (by omega : 2 ≤ Q) hdiv hα
    have hb := realError_divisor_bounds (by omega : 2 ≤ Q) hdiv hβ
    rw [intervalError_eq_sub, abs_lt]
    constructor <;> linarith

end BrunTitchmarsh
