import EulerSixthPowersDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.GCD.Basic

open scoped Classical

namespace EulerSixthPowersDag.PrimitiveSixthPowerReductionAdapter


private def gcdSix (a₁ a₂ a₃ a₄ a₅ b : ℕ) : ℕ :=
  (a₁.gcd a₂ |>.gcd a₃ |>.gcd a₄ |>.gcd a₅).gcd b

private lemma gcdSix_mul (g a₁ a₂ a₃ a₄ a₅ b : ℕ) :
    gcdSix (g*a₁) (g*a₂) (g*a₃) (g*a₄) (g*a₅) (g*b) = g * gcdSix a₁ a₂ a₃ a₄ a₅ b := by
  simp only [gcdSix, Nat.gcd_mul_left]

theorem primitive_sixth_power_ok : EulerSixthPowersDag.Specs.PrimitiveSixthPowerReductionAdapterSpec := by

  rintro ⟨a₁, a₂, a₃, a₄, a₅, b, hb, hab⟩
  let d₁ := a₁.gcd a₂
  let d₂ := d₁.gcd a₃
  let d₃ := d₂.gcd a₄
  let d₄ := d₃.gcd a₅
  let g := d₄.gcd b
  have hgd₄ : g ∣ d₄ := Nat.gcd_dvd_left _ _
  have hgd₃ : g ∣ d₃ := hgd₄.trans (Nat.gcd_dvd_left _ _)
  have hgd₂ : g ∣ d₂ := hgd₃.trans (Nat.gcd_dvd_left _ _)
  have hgd₁ : g ∣ d₁ := hgd₂.trans (Nat.gcd_dvd_left _ _)
  have hg₁ : g ∣ a₁ := hgd₁.trans (Nat.gcd_dvd_left _ _)
  have hg₂ : g ∣ a₂ := hgd₁.trans (Nat.gcd_dvd_right _ _)
  have hg₃ : g ∣ a₃ := hgd₂.trans (Nat.gcd_dvd_right _ _)
  have hg₄ : g ∣ a₄ := hgd₃.trans (Nat.gcd_dvd_right _ _)
  have hg₅ : g ∣ a₅ := hgd₄.trans (Nat.gcd_dvd_right _ _)
  have hgb : g ∣ b := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgb (by omega)
  have h₁ := Nat.mul_div_cancel' hg₁
  have h₂ := Nat.mul_div_cancel' hg₂
  have h₃ := Nat.mul_div_cancel' hg₃
  have h₄ := Nat.mul_div_cancel' hg₄
  have h₅ := Nat.mul_div_cancel' hg₅
  have h₆ := Nat.mul_div_cancel' hgb
  refine ⟨![a₁/g, a₂/g, a₃/g, a₄/g, a₅/g], b/g, ?_, ?_, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) hgb) hg
  · change gcdSix (a₁/g) (a₂/g) (a₃/g) (a₄/g) (a₅/g) (b/g) = 1
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← gcdSix_mul, h₁, h₂, h₃, h₄, h₅, h₆, Nat.mul_one]
    rfl
  · change (a₁/g)^6 + (a₂/g)^6 + (a₃/g)^6 + (a₄/g)^6 + (a₅/g)^6 = (b/g)^6
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 6) hg)
    simp only [Nat.mul_add, ← mul_pow, h₁, h₂, h₃, h₄, h₅, h₆]
    exact hab


end EulerSixthPowersDag.PrimitiveSixthPowerReductionAdapter
