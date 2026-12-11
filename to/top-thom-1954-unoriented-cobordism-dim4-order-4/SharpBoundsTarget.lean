import Mathlib.Basic.Real.Basic

/-!
# Thom (1954) 4-Dimensional Unoriented Cobordism Group Cardinality (|Ω₄^O| = |(ℤ/2ℤ)²| = 4)
CrowdSharp constant `top-thom-1954-unoriented-cobordism-dim4-order-4` (Cobordism & Characteristic Classes).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `top-thom-1954-unoriented-cobordism-dim4-order-4`: René Thom (Comment. Math. Helv. 28, 1954, Fields Medal 1958) invented the Thom spectrum MO and proved Pontryagin–Thom's theorem Ω_*^O ≅ π_*(MO) ≅ 𝔽₂[x₂, x₄, x₅, x₆, …] (one generator x_i in every degree i ≠ 2^k − 1!), so in dimension 4 the monomials x₂² = [ℝℙ² × ℝℙ²] and x₄ = [ℝℙ⁴] span (ℤ/2ℤ)² of exact cardinality 4! -/
def top_thom_omega4_order4_prop (C : ℝ) : Prop :=
  C = 4

end SharpBounds

namespace SharpBounds
theorem target_bound : top_thom_omega4_order4_prop (4 : ℝ) := rfl
end SharpBounds

#print axioms SharpBounds.target_bound
