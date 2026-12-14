import LanderParkinSelfridgeDag.Specs

open scoped Classical

namespace LanderParkinSelfridgeDag.CoprimeTo21PrimitiveDescentLpsGate


theorem coprime21_descent_lps_gate_ok : LanderParkinSelfridgeDag.Specs.CoprimeTo21PrimitiveDescentLpsGateSpec := by

  intro mod7 mod9 small frontier a₁ a₂ a₃ a₄ a₅ b
  induction b using Nat.strongRecOn generalizing a₁ a₂ a₃ a₄ a₅ with
  | ind b ih =>
    intro h₁ h₂ h₃ h₄ h₅ hb eqn
    have descend (d : ℕ) (hd : 1 < d)
        (hbD : d ∣ b) (hd₁ : d ∣ a₁) (hd₂ : d ∣ a₂)
        (hd₃ : d ∣ a₃) (hd₄ : d ∣ a₄) (hd₅ : d ∣ a₅) : False := by
      have pos (x : ℕ) (hx : 1 ≤ x) (hxD : d ∣ x) : 1 ≤ x/d :=
        Nat.div_pos (Nat.le_of_dvd hx hxD) (by omega)
      apply ih (b/d) (Nat.div_lt_self hb hd) (a₁/d) (a₂/d) (a₃/d) (a₄/d) (a₅/d)
        (pos _ h₁ hd₁) (pos _ h₂ hd₂) (pos _ h₃ hd₃) (pos _ h₄ hd₄) (pos _ h₅ hd₅)
        (pos _ hb hbD)
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 6) (by omega : 0 < d))
      simp only [Nat.mul_add, ← Nat.mul_pow, Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂,
        Nat.mul_div_cancel' hd₃, Nat.mul_div_cancel' hd₄, Nat.mul_div_cancel' hd₅,
        Nat.mul_div_cancel' hbD]
      exact eqn
    by_cases h7 : 7 ∣ b
    · obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := (mod7 a₁ a₂ a₃ a₄ a₅ b eqn).1 h7
      exact descend 7 (by decide) h7 d₁ d₂ d₃ d₄ d₅
    by_cases h3 : 3 ∣ b
    · obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := (mod9 a₁ a₂ a₃ a₄ a₅ b eqn).1 h3
      exact descend 3 (by decide) h3 d₁ d₂ d₃ d₄ d₅
    by_cases hSmall : b≤21
    · exact small a₁ a₂ a₃ a₄ a₅ b h₁ h₂ h₃ h₄ h₅ hb hSmall eqn
    · exact frontier a₁ a₂ a₃ a₄ a₅ b h₁ h₂ h₃ h₄ h₅ (by omega) h3 h7 eqn


end LanderParkinSelfridgeDag.CoprimeTo21PrimitiveDescentLpsGate
