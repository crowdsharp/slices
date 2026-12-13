import FourExponentialsDag.Specs

namespace FourExponentialsDag.AllProductsIrrationalFourExponentialsGate

open Specs

theorem irrational_products_4exp_gate_ok : AllProductsIrrationalFourExponentialsGateSpec := by
  intro hnonzero hrat hirrat x₁ x₂ y₁ y₂ hx hy
  obtain ⟨hx₁, hx₂⟩ := hnonzero x₁ x₂ hx
  obtain ⟨hy₁, hy₂⟩ := hnonzero y₁ y₂ hy
  have rational_product {u v : ℂ} (hn : u * v ≠ 0) {q : ℚ} (h : u * v = (q : ℂ)) :
      Transcendental ℚ (Complex.exp (u * v)) := by
    rw [h]
    apply hrat q
    rintro rfl
    exact hn (by simpa using h)
  by_cases h₁ : ∃ q : ℚ, x₁ * y₁ = (q : ℂ)
  · obtain ⟨q, hq⟩ := h₁
    exact Or.inl (rational_product (mul_ne_zero hx₁ hy₁) hq)
  by_cases h₂ : ∃ q : ℚ, x₁ * y₂ = (q : ℂ)
  · obtain ⟨q, hq⟩ := h₂
    exact Or.inr (Or.inl (rational_product (mul_ne_zero hx₁ hy₂) hq))
  by_cases h₃ : ∃ q : ℚ, x₂ * y₁ = (q : ℂ)
  · obtain ⟨q, hq⟩ := h₃
    exact Or.inr (Or.inr (Or.inl (rational_product (mul_ne_zero hx₂ hy₁) hq)))
  by_cases h₄ : ∃ q : ℚ, x₂ * y₂ = (q : ℂ)
  · obtain ⟨q, hq⟩ := h₄
    exact Or.inr (Or.inr (Or.inr (rational_product (mul_ne_zero hx₂ hy₂) hq)))
  exact hirrat x₁ x₂ y₁ y₂ hx hy
    (fun q => ⟨fun h => h₁ ⟨q,h⟩, fun h => h₂ ⟨q,h⟩, fun h => h₃ ⟨q,h⟩, fun h => h₄ ⟨q,h⟩⟩)

#print axioms irrational_products_4exp_gate_ok

end FourExponentialsDag.AllProductsIrrationalFourExponentialsGate
