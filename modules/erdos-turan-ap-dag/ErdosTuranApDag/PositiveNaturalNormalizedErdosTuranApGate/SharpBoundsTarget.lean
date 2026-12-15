import ErdosTuranApDag.Specs

open scoped Classical
open ErdosTuranApDag.Specs

namespace ErdosTuranApDag.PositiveNaturalNormalizedErdosTuranApGate


theorem pos_nat_erdos_turan_ap_gate_ok : ErdosTuranApDag.Specs.PositiveNaturalNormalizedErdosTuranApGateSpec := by
  intro htail _ _ hAP A hA k hk
  let Apos : Set ℕ := {n : ℕ | n ∈ A ∧ 0 < n}
  have hzero : 0 ∉ Apos := by simp [Apos]
  have hdiv : HasDivergentReciprocals Apos := (htail A 0 hA).1
  obtain ⟨a, d, _, hd, h⟩ := hAP Apos hzero hdiv k hk
  exact ⟨a, d, hd, fun j hj => (h j hj).1⟩

end ErdosTuranApDag.PositiveNaturalNormalizedErdosTuranApGate
