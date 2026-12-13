/- CrowdSharp Constructive Sub-DAG Sink Module: `SpernerFixedPointDag.ApexClosure`
   Role: Top-level .olean assembly sink importing SpernerFixedPointDag building blocks to close summit-sperner-parity-discrete-fixed-point
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import SpernerFixedPointDag.Specs
import SpernerFixedPointDag.OneDimSpernerOddParityWitness
import SpernerFixedPointDag.DiscreteSignChangeGridBracketAdapter
import SpernerFixedPointDag.LipschitzGridApproxFixedPointWitness
import SpernerFixedPointDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (N : ℕ) (c : Fin (N + 2) → Bool),
    c 0 ≠ c (Fin.last (N + 1)) →
    ((Finset.univ.filter (fun k : Fin (N + 1) => c k.castSucc ≠ c k.succ)).card) % 2 = 1) ∧
  (∀ (N : ℕ) (L : ℝ) (f : ℝ → ℝ),
    1 ≤ N → 0 ≤ L →
    0 ≤ f 0 → f 1 ≤ 1 →
    (∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) →
    ∃ k ∈ Finset.Icc 0 N,
      |f ((k : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ)| ≤ (1 / 2 : ℝ) * (L + 1) / (N : ℝ))

theorem target_theorem : target_conjecture :=
  SpernerFixedPointDag.ReductionGate.reduction_gate_ok
    SpernerFixedPointDag.OneDimSpernerOddParityWitness.one_dim_sperner_parity_ok
    SpernerFixedPointDag.LipschitzGridApproxFixedPointWitness.lipschitz_grid_fixpt_ok

#print axioms SharpBounds.target_theorem
end SharpBounds
