import Mathlib.NumberTheory.MahlerMeasure

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Kronecker's theorem (1857) — if a monic integer polynomial
    `P ∈ ℤ[X]` has `P(0) ≠ 0` and every complex root on the closed unit disk `‖z‖ ≤ 1`, then
    every complex root is a root of unity (`C = 1`). -/
def B24LehmerKroneckerM1CyclotomicBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ P : Polynomial ℤ, P.Monic → P.coeff 0 ≠ 0 →
    (∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ ≤ 1) →
    ∀ z : ℂ, Polynomial.aeval z P = 0 → ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 1

end SharpBounds

namespace SharpBounds
open Polynomial in
theorem target_bound : B24LehmerKroneckerM1CyclotomicBound (1) := by
  refine ⟨rfl,?_⟩
  intro P hm hconst hunit z hz
  have hmon := hm.map (Int.castRingHom ℂ)
  have hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hmon.leadingCoeff, norm_one,one_mul]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
    exact max_eq_left (hunit w (Polynomial.mem_aroots.mp hw).2)
  have hz0 : z ≠ 0 := by
    intro he
    subst z
    rw [← Polynomial.coeff_zero_eq_aeval_zero'] at hz
    change ((P.coeff 0 : ℤ) : ℂ) = 0 at hz
    exact hconst (by exact_mod_cast hz)
  exact Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hM hz0 (Polynomial.mem_aroots.mpr ⟨hm.ne_zero,hz⟩)
end SharpBounds

#print axioms SharpBounds.target_bound
