/- CrowdSharp Constructive Sub-DAG Sink Module: `SubmodularGreedyDag.ApexClosure`
   Role: Top-level .olean assembly sink importing SubmodularGreedyDag building blocks to close summit-submodular-greedy-nemhauser
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import SubmodularGreedyDag.Specs
import SubmodularGreedyDag.SubmodularStepMarginalDeficitWitness
import SubmodularGreedyDag.GeometricDeficitContractionAdapter
import SubmodularGreedyDag.OneMinusInvPowLeExpNegOneWitness
import SubmodularGreedyDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n k : ℕ) (f : Finset (Fin n) → ℝ) (S : ℕ → Finset (Fin n)),
    1 ≤ k →
    f ∅ = 0 →
    (∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B) →
    (∀ (A B : Finset (Fin n)) (e : Fin n), e ∉ B → A ⊆ B → f (insert e B) - f B ≤ f (insert e A) - f A) →
    S 0 = ∅ →
    (∀ t : ℕ, t < k → ∃ e : Fin n, S (t + 1) = insert e (S t) ∧ ∀ x : Fin n, f (insert x (S t)) ≤ f (S (t + 1))) →
    ∀ T : Finset (Fin n), T.card ≤ k →
      (1 - Real.exp (-1)) * f T ≤ f (S k)

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `SubmodularGreedyDag.*` modules:
theorem target_theorem : target_conjecture :=
  SubmodularGreedyDag.ReductionGate.reduction_gate_ok
    SubmodularGreedyDag.SubmodularStepMarginalDeficitWitness.submodular_step_deficit_ok
    SubmodularGreedyDag.GeometricDeficitContractionAdapter.geometric_deficit_contr_ok
    SubmodularGreedyDag.OneMinusInvPowLeExpNegOneWitness.one_minus_inv_exp_ok

#print axioms target_theorem

end SharpBounds
