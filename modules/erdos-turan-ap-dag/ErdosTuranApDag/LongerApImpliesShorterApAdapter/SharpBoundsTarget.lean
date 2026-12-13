import ErdosTuranApDag.Specs

open scoped Classical

namespace ErdosTuranApDag.LongerApImpliesShorterApAdapter


theorem longer_ap_shorter_ap_ok : ErdosTuranApDag.Specs.LongerApImpliesShorterApAdapterSpec := by
  intro A k₁ k₂ hk ⟨a, d, hd, hmem⟩
  exact ⟨a, d, hd, fun j hj => hmem j (lt_of_lt_of_le hj hk)⟩

end ErdosTuranApDag.LongerApImpliesShorterApAdapter
