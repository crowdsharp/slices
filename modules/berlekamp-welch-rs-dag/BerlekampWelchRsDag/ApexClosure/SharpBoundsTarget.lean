/- CrowdSharp Constructive Sub-DAG Sink Module: `BerlekampWelchRsDag.ApexClosure`
   Role: Top-level .olean assembly sink importing BerlekampWelchRsDag building blocks to close summit-berlekamp-welch-reed-solomon-decoding
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import BerlekampWelchRsDag.Specs
import BerlekampWelchRsDag.AgreementSetRootVanishingWitness
import BerlekampWelchRsDag.DifferencePolynomialDegreeCapAdapter
import BerlekampWelchRsDag.InjectiveNodesRootDegreeVanishingWitness
import BerlekampWelchRsDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n k e : ℕ) (x y : Fin n → ℝ) (P E Q : Polynomial ℝ),
    1 ≤ k → 2 * e + k ≤ n →
    Function.Injective x →
    P.natDegree < k → E ≠ 0 → E.natDegree ≤ e → (Q = 0 ∨ Q.natDegree < k + e) →
    (Finset.univ.filter (fun i : Fin n => y i ≠ P.eval (x i))).card ≤ e →
    (∀ i : Fin n, Q.eval (x i) = (y i) * (E.eval (x i))) →
    Q = P * E

theorem target_theorem : target_conjecture :=
  BerlekampWelchRsDag.ReductionGate.reduction_gate_ok
    BerlekampWelchRsDag.AgreementSetRootVanishingWitness.agreement_roots_bw_ok
    BerlekampWelchRsDag.DifferencePolynomialDegreeCapAdapter.diff_poly_deg_bw_ok
    BerlekampWelchRsDag.InjectiveNodesRootDegreeVanishingWitness.inj_nodes_vanish_bw_ok

#print axioms target_theorem

end SharpBounds
