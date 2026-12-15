import EffectiveBakerTwoLogsDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace EffectiveBakerTwoLogsDag.ReductionGate
open EffectiveBakerTwoLogsDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro coarse scaling narrow a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hneq
  let D := fun x y : ℕ => (y : ℝ) * Real.log (a₂ : ℝ) - (x : ℝ) * Real.log (a₁ : ℝ)
  let h₁ := max (Real.log (a₁ : ℝ)) 1
  let h₂ := max (Real.log (a₂ : ℝ)) 1
  let H := fun x y : ℕ => max (Real.log ((x : ℝ) / h₂ + (y : ℝ) / h₁) + 0.14) 21
  change Real.exp (-25 * h₁ * h₂ * H b₁ b₂ ^ 2) ≤ |D b₁ b₂|
  by_cases hgap : (1 / 2 : ℝ) ≤ |D b₁ b₂|
  · exact coarse a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hneq (Or.inl hgap)
  by_cases hdep : ∃ a r₁ r₂ : ℕ, 2 ≤ a ∧ 1 ≤ r₁ ∧ 1 ≤ r₂ ∧ a₁ = a ^ r₁ ∧ a₂ = a ^ r₂
  · exact coarse a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hneq (Or.inr hdep)
  let g := Nat.gcd b₁ b₂
  let u := b₁ / g
  let v := b₂ / g
  obtain ⟨hg, hH⟩ := scaling a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
  change 1 ≤ g at hg
  change H u v ≤ H b₁ b₂ at hH
  have hu : u * g = b₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left b₁ b₂)
  have hv : v * g = b₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right b₁ b₂)
  have hu₁ : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hb₁ (Nat.gcd_dvd_left b₁ b₂)) hg
  have hv₁ : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd hb₂ (Nat.gcd_dvd_right b₁ b₂)) hg
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have hu' : (u : ℝ) * (g : ℝ) = (b₁ : ℝ) := by exact_mod_cast hu
  have hv' : (v : ℝ) * (g : ℝ) = (b₂ : ℝ) := by exact_mod_cast hv
  have hg' : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hD : D b₁ b₂ = (g : ℝ) * D u v := by
    dsimp only [D]
    rw [← hu', ← hv']
    ring
  have hle : |D u v| ≤ |D b₁ b₂| := by
    rw [hD, abs_mul, show |(g : ℝ)| = (g : ℝ) from abs_of_nonneg (Nat.cast_nonneg g)]
    exact le_mul_of_one_le_left (abs_nonneg _) hg'
  have hsmall : |D u v| < (1 / 2 : ℝ) := hle.trans_lt (lt_of_not_ge hgap)
  have hn : Real.exp (-25 * h₁ * h₂ * H u v ^ 2) ≤ |D u v| :=
    narrow a₁ a₂ u v ha₁ ha₂ hu₁ hv₁ hcop hdep hsmall
  have hHpos (x y : ℕ) : 0 ≤ H x y := (by norm_num : (0 : ℝ) ≤ 21).trans (le_max_right _ _)
  have hsquare := (sq_le_sq₀ (hHpos u v) (hHpos b₁ b₂)).2 hH
  have hcoeff : (0 : ℝ) ≤ 25 * h₁ * h₂ :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_right _ _)))
      (zero_le_one.trans (le_max_right _ _))
  have he := neg_le_neg (mul_le_mul_of_nonneg_left hsquare hcoeff)
  have exp_le : Real.exp (-25 * h₁ * h₂ * H b₁ b₂ ^ 2) ≤
      Real.exp (-25 * h₁ * h₂ * H u v ^ 2) := Real.exp_le_exp.mpr (by linarith only [he])
  exact (exp_le.trans hn).trans hle
#print axioms reduction_gate_ok
end EffectiveBakerTwoLogsDag.ReductionGate
