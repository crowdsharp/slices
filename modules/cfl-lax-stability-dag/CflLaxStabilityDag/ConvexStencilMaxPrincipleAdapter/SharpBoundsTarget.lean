import CflLaxStabilityDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CflLaxStabilityDag.ConvexStencilMaxPrincipleAdapter


theorem convex_stencil_max_principle_ok : CflLaxStabilityDag.Specs.ConvexStencilMaximumPrincipleAdapterSpec := by
  intro m r hm hr hhalf u B _ hu i
  dsimp only
  let L : Fin (2 * m) := ⟨(i.val + 2 * m - 1) % (2 * m),
    Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two hm)⟩
  let R : Fin (2 * m) := ⟨(i.val + 1) % (2 * m),
    Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two hm)⟩
  change |(1 - 2 * r) * u i + r * u L + r * u R| ≤ B
  have hw : 0 ≤ 1 - 2 * r := by linarith
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp (hu i)
  obtain ⟨hL₁, hL₂⟩ := abs_le.mp (hu L)
  obtain ⟨hR₁, hR₂⟩ := abs_le.mp (hu R)
  exact abs_le.mpr ⟨by
    nlinarith [mul_le_mul_of_nonneg_left hi₁ hw, mul_le_mul_of_nonneg_left hL₁ hr,
      mul_le_mul_of_nonneg_left hR₁ hr],
    by
    nlinarith [mul_le_mul_of_nonneg_left hi₂ hw, mul_le_mul_of_nonneg_left hL₂ hr,
      mul_le_mul_of_nonneg_left hR₂ hr]⟩

end CflLaxStabilityDag.ConvexStencilMaxPrincipleAdapter
