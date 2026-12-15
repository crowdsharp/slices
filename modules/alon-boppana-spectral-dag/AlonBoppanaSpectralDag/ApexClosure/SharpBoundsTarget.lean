/- CrowdSharp Constructive Sub-DAG Sink Module: `AlonBoppanaSpectralDag.ApexClosure`
   Role: Top-level .olean assembly sink importing AlonBoppanaSpectralDag building blocks to close summit-alon-boppana-spectral-floor
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import AlonBoppanaSpectralDag.Specs
import AlonBoppanaSpectralDag.DegreeTwoRegularAlonBoppanaEliminator
import AlonBoppanaSpectralDag.DisjointBipolarMeanZeroRayleighAdapter
import AlonBoppanaSpectralDag.DegreeThreePlusNilliRadialWitness
import AlonBoppanaSpectralDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (d : ℕ) (ε : ℝ),
    2 ≤ d → 0 < ε →
    ∃ N₀ : ℕ, ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      N₀ ≤ n →
      (∀ u : Fin n, adj u u = false) →
      (∀ u v : Fin n, adj u v = adj v u) →
      (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
      ∃ x : Fin n → ℝ,
        (∑ u : Fin n, x u = 0) ∧
        (∃ u : Fin n, x u ≠ 0) ∧
        (2 * Real.sqrt ((d : ℝ) - 1) - ε) * (∑ u : Fin n, (x u) ^ 2) ≤
          ∑ u : Fin n, ∑ v : Fin n, (if adj u v = true then x u * x v else 0)

theorem target_theorem : target_conjecture :=
  AlonBoppanaSpectralDag.ReductionGate.reduction_gate_ok
    AlonBoppanaSpectralDag.DegreeTwoRegularAlonBoppanaEliminator.deg_two_alon_boppana_ok
    AlonBoppanaSpectralDag.DegreeThreePlusNilliRadialWitness.deg_three_plus_nilli_ok

#print axioms target_theorem

end SharpBounds
