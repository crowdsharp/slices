/- CrowdSharp Constructive Sub-DAG Sink Module: `DelsarteKrawtchoukDag.ApexClosure`
   Role: Top-level .olean assembly sink importing DelsarteKrawtchoukDag building blocks to close summit-delsarte-linear-programming-code-bound
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import DelsarteKrawtchoukDag.Specs
import DelsarteKrawtchoukDag.KrawtchoukWalshShellIdentityWitness
import DelsarteKrawtchoukDag.WalshCharacterXorFactorizationAdapter
import DelsarteKrawtchoukDag.WalshDualMomentSumOfSquaresWitness
import DelsarteKrawtchoukDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n k : ℕ) (Code : Finset (Fin n → Bool)),
    k ≤ n →
    let kraw := fun w : ℕ =>
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ j) * (Nat.choose w j : ℤ) * (Nat.choose (n - w) (k - j) : ℤ)
    let dH := fun u v : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card
    0 ≤ ∑ u ∈ Code, ∑ v ∈ Code, kraw (dH u v)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `DelsarteKrawtchoukDag.*` modules:
theorem target_theorem : target_conjecture :=
  DelsarteKrawtchoukDag.ReductionGate.reduction_gate_ok
    DelsarteKrawtchoukDag.KrawtchoukWalshShellIdentityWitness.krawtchouk_walsh_id_ok
    DelsarteKrawtchoukDag.WalshCharacterXorFactorizationAdapter.walsh_xor_factor_ok
    DelsarteKrawtchoukDag.WalshDualMomentSumOfSquaresWitness.walsh_sos_nonneg_ok

#print axioms target_theorem

end SharpBounds
