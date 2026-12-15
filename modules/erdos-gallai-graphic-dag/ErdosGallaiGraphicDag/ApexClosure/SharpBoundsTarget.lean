/- CrowdSharp Constructive Sub-DAG Sink Module: `ErdosGallaiGraphicDag.ApexClosure`
   Role: Top-level .olean assembly sink importing ErdosGallaiGraphicDag building blocks to close summit-erdos-gallai-havel-hakimi-graphic
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import ErdosGallaiGraphicDag.Specs
import ErdosGallaiGraphicDag.GraphicNecessityDoubleCountAdapter
import ErdosGallaiGraphicDag.DegreeCapAndZeroBaseAdapter
import ErdosGallaiGraphicDag.ErdosGallaiSufficiencyWitness
import ErdosGallaiGraphicDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ),
    (∀ i₁ i₂ : Fin n, i₁ ≤ i₂ → d i₂ ≤ d i₁) →
    ((∃ adj : Fin n → Fin n → Bool,
      (∀ u : Fin n, adj u u = false) ∧
      (∀ u v : Fin n, adj u v = adj v u) ∧
      (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card = d u)) ↔
     (((∑ i : Fin n, d i) % 2 = 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), d i) ≤
          k * (k - 1) + (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k))))

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `ErdosGallaiGraphicDag.*` modules:
-- theorem target_theorem : target_conjecture := ...


theorem target_theorem : target_conjecture := by
  exact ErdosGallaiGraphicDag.ReductionGate.reduction_gate_ok
    ErdosGallaiGraphicDag.GraphicNecessityDoubleCountAdapter.graphic_necessity_ok
    ErdosGallaiGraphicDag.DegreeCapAndZeroBaseAdapter.degree_cap_zero_base_ok
    ErdosGallaiGraphicDag.ErdosGallaiSufficiencyWitness.erdos_gallai_sufficiency_ok

end SharpBounds

#print axioms SharpBounds.target_theorem
