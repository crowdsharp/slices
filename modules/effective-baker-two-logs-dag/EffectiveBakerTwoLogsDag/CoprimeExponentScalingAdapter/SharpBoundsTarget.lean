import EffectiveBakerTwoLogsDag.Specs
namespace EffectiveBakerTwoLogsDag.CoprimeExponentScalingAdapter
open EffectiveBakerTwoLogsDag.Specs
theorem coprime_exponent_scaling_ok : CoprimeExponentScalingAdapterSpec := by
  intro a₁ a₂ b₁ b₂ _ _ hb₁ hb₂
  let g := Nat.gcd b₁ b₂
  let h₁ : ℝ := max (Real.log (a₁ : ℝ)) 1
  let h₂ : ℝ := max (Real.log (a₂ : ℝ)) 1
  change 1 ≤ g ∧
    max (Real.log (((b₁ / g : ℕ) : ℝ) / h₂ + ((b₂ / g : ℕ) : ℝ) / h₁) + 0.14) 21 ≤
    max (Real.log ((b₁ : ℝ) / h₂ + (b₂ : ℝ) / h₁) + 0.14) 21
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b₂ hb₁
  have hh₁ : 0 < h₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hh₂ : 0 < h₂ := zero_lt_one.trans_le (le_max_right _ _)
  have ha₁ : 0 < b₁ / g := Nat.div_pos (Nat.le_of_dvd hb₁ (Nat.gcd_dvd_left b₁ b₂)) hg
  have hA₁ : (0 : ℝ) < ((b₁ / g : ℕ) : ℝ) := by exact_mod_cast ha₁
  have hB₁ : (((b₁ / g : ℕ) : ℝ)) ≤ (b₁ : ℝ) := by exact_mod_cast (Nat.div_le_self b₁ g)
  have hB₂ : (((b₂ / g : ℕ) : ℝ)) ≤ (b₂ : ℝ) := by exact_mod_cast (Nat.div_le_self b₂ g)
  refine ⟨hg, max_le_max ?_ le_rfl⟩
  apply add_le_add_left
  apply Real.log_le_log
  · exact add_pos_of_pos_of_nonneg (div_pos hA₁ hh₂) (div_nonneg (Nat.cast_nonneg _) hh₁.le)
  · exact add_le_add (div_le_div_of_nonneg_right hB₁ hh₂.le)
      (div_le_div_of_nonneg_right hB₂ hh₁.le)
#print axioms coprime_exponent_scaling_ok
end EffectiveBakerTwoLogsDag.CoprimeExponentScalingAdapter
