import LeftoverHashExtractorDag.Specs
import LeftoverHashExtractorDag.TwoUniversalCollisionL2VarianceWitness
import LeftoverHashExtractorDag.FiniteTableCauchySchwarzL1L2Adapter
import LeftoverHashExtractorDag.SingleBucketM1ZeroTvEliminator
import LeftoverHashExtractorDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (S U M : ℕ) (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ),
    1 ≤ S → 1 ≤ M →
    (∀ x : Fin U, 0 ≤ P x) → (∑ x : Fin U, P x = 1) →
    (∀ x₁ x₂ : Fin U, x₁ ≠ x₂ → M * ((Finset.univ.filter (fun s : Fin S => H s x₁ = H s x₂)).card) ≤ S) →
    ((((1 : ℝ) / (S : ℝ)) * ∑ s : Fin S,
      ((1 / 2 : ℝ) * ∑ y : Fin M,
        |(∑ x ∈ Finset.univ.filter (fun x : Fin U => H s x = y), P x) - (1 : ℝ) / (M : ℝ)|)) ^ 2) ≤
      ((1 / 4 : ℝ) * (M : ℝ)) * (∑ x : Fin U, (P x) ^ 2)

example : target_conjecture = LeftoverHashExtractorDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
LeftoverHashExtractorDag.ReductionGate.reduction_gate_ok
    LeftoverHashExtractorDag.TwoUniversalCollisionL2VarianceWitness.two_univ_l2_var_ok
    LeftoverHashExtractorDag.FiniteTableCauchySchwarzL1L2Adapter.fin_table_cs_l1_l2_ok

end SharpBounds
