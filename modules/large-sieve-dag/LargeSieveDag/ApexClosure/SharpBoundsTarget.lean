/- CrowdSharp Constructive Sub-DAG Sink Module: `LargeSieveDag.ApexClosure`
   Role: Top-level .olean assembly sink importing LargeSieveDag building blocks to close summit-large-sieve-constants
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import LargeSieveDag.Specs
import LargeSieveDag.DualityAdapter
import LargeSieveDag.VaalerMajorant
import LargeSieveDag.DualMajorantExchange
import LargeSieveDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (N R : ℕ) (a : ℕ → ℂ) (α : Fin R → ℝ) (δ : ℝ), 1 ≤ N → 0 < δ → δ ≤ (1 / 2 : ℝ) → (∀ i j : Fin R, i ≠ j → δ ≤ |α i - α j - (round (α i - α j) : ℝ)|) → ((Finset.univ : Finset (Fin R)).sum (fun r => ‖(Finset.Icc 1 N).sum (fun n => a n * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α r)))‖ ^ 2)) ≤ ((N - 1 : ℕ) + 1 / δ) * ((Finset.Icc 1 N).sum (fun n => ‖a n‖ ^ 2))

theorem target_theorem : target_conjecture :=
  LargeSieveDag.ReductionGate.reduction_gate_ok
    LargeSieveDag.DualityAdapter.duality_adapter_ok
    LargeSieveDag.VaalerMajorant.vaaler_majorant_ok
    LargeSieveDag.DualMajorantExchange.dual_majorant_exchange_ok

#print axioms target_theorem

end SharpBounds
